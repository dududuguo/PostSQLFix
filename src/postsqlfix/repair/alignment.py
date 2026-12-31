import re
import sqlite3

from sqlglot import exp, parse
from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.alignment_sources import visible_attributes
from postsqlfix.repair.feedback import EMPTY, candidate_response, infrastructure, normalize_response


def _safe_text(value) -> str:
    """Normalize optional schema/parser values to a safe string."""
    if value is None:
        return ""
    return str(value)


def _safe_lower(value) -> str:
    return _safe_text(value).lower()


def find_column(
    schema: dict, operator: str, condition_value: str, sql_executor, allowed_tables=None
) -> list:
    """
    在数据库中查找满足条件的列
    参数:
    schema: dict - 数据库架构
    operator: str - 比较操作符(=, >, <, LIKE等)
    condition_value: 任意类型 - 要查找的值
    sql_executor - SQL执行器对象（可以是db_connection或sql_executor）
    allowed_tables: list - 允许搜索的表列表（如果为None，搜索所有表）

    返回:
    list - 匹配的列，格式为 [(table_name, column_name), ...]
    """

    matching_columns = []
    _dict = schema["Cols"]
    if allowed_tables:
        tables = [t for t in _dict.keys() if t in allowed_tables]
    else:
        tables = list(_dict.keys())

    if operator.upper() == "BETWEEN":
        formatted_value = condition_value
    elif isinstance(condition_value, str):
        escaped_value = condition_value.replace("'", "''")
        formatted_value = f"'{escaped_value}'"
    else:
        formatted_value = condition_value

    total_checks = 0
    for table_name in tables:
        columns = _dict[table_name]

        for column_name in columns:
            total_checks += 1
            safe_column_name = f'"{column_name}"' if " " in column_name else column_name

            try:
                if operator.upper() == "BETWEEN" and "AND" in str(condition_value).upper():
                    query = f"SELECT COUNT(*) FROM {table_name} WHERE {safe_column_name} {operator} {condition_value}"
                    params = None
                elif operator.upper() in ["IN", "NOT IN"]:
                    query = f"SELECT COUNT(*) FROM {table_name} WHERE {safe_column_name} {operator} ({formatted_value})"
                    params = None
                else:
                    query = (
                        f"SELECT COUNT(*) FROM {table_name} WHERE {safe_column_name} {operator} ?"
                    )
                    params = (condition_value,)
                if hasattr(sql_executor, "cursor"):
                    cursor = sql_executor.cursor()
                    if params:
                        cursor.execute(query, params)
                    else:
                        cursor.execute(query)
                    count = cursor.fetchone()[0]
                elif hasattr(sql_executor, "execute"):
                    if params:
                        escaped_val = str(condition_value).replace("'", "''")
                        fallback_query = f"SELECT COUNT(*) FROM {table_name} WHERE {safe_column_name} {operator} '{escaped_val}'"
                        result, error = sql_executor.execute(fallback_query)
                    else:
                        result, error = sql_executor.execute(query)
                    if error:
                        raise Exception(error)
                    count = result[0][0] if result else 0
                elif callable(sql_executor):
                    continue
                else:
                    continue

                if count > 0:
                    match_info = {
                        "table": table_name,
                        "column": column_name,
                        "operator": operator,
                        "value": condition_value,
                    }
                    matching_columns.append(match_info)
            except Exception:
                continue

    return matching_columns


def _has_rows(executor, sql_text, *, mysql_candidate=False):
    """Distinguish an empty probe (False) from a failed probe (None)."""
    if callable(getattr(type(executor), "cursor", None)):
        cursor = executor.cursor()
        try:
            cursor.execute(sql_text)
            present = cursor.fetchone() is not None
            if present:
                # A late row can still raise, even after a successful fetch.
                while cursor.fetchmany(4096):
                    pass
            if mysql_candidate:
                from postsqlfix.repair.repair_executor import concat_warning

                if concat_warning(cursor, sql_text):
                    return None
            return present
        finally:
            cursor.close()
    response = (
        candidate_response(executor, sql_text) if mysql_candidate else executor.execute(sql_text)
    )
    _, error = normalize_response(response)
    if error == EMPTY:
        return False
    if infrastructure(error):
        if re.search(r"(?i)\b(?:timeout(?:error)?|timed out|3024)\b", error):
            raise TimeoutError(error)
        raise RuntimeError(error)
    return True if error is None else None


def _predicate_alignment(sql_text, schema, executor, validator, dialect, *, checked_empty=False):
    """Substitute only a bound column token in a failing outer WHERE predicate."""
    if dialect == "mysql":
        tree = parse_mysql_query(sql_text)
    else:
        statements = [
            x
            for x in parse(sql_text, read=dialect)
            if x is not None and not isinstance(x, exp.Semicolon)
        ]
        if len(statements) != 1:
            return sql_text
        tree = statements[0]
    if (
        not isinstance(tree, exp.Select)
        or tree.args.get("where") is None
        or tree.find(exp.Into, exp.DML, exp.DDL, exp.Lock)
    ):
        return sql_text
    if not checked_empty:
        if validator.validate_sql(sql_text).errors or _has_rows(executor, sql_text) is not False:
            return sql_text
    sources = visible_attributes(tree, schema, validator, dialect)
    if not sources:
        return sql_text
    meta = getattr(validator, "schema", None)
    fold = dialect == "sqlite" or (
        dialect == "mysql" and getattr(meta, "lower_case_table_names", 0)
    )
    role = str.lower if fold else str
    label = str.casefold

    def probe(condition):
        # Probe in the same source relation. A matching row discarded by
        # the original JOIN is not evidence for a column substitution.
        query = exp.select("1").limit(1)
        for clause in ("with", "with_", "from", "from_"):
            if tree.args.get(clause):
                query.set(clause, tree.args[clause].copy())
        query.set("joins", [join.copy() for join in tree.args.get("joins", [])])
        return _has_rows(executor, query.where(condition.copy()).sql(dialect=dialect))

    def literal(node):
        return isinstance(node, (exp.Literal, exp.Null, exp.Boolean)) or (
            isinstance(node, exp.Neg) and isinstance(node.this, exp.Literal) and node.this.is_number
        )

    def operands(term):
        if isinstance(term, exp.Between):
            return [term.args["low"], term.args["high"]]
        if isinstance(term, exp.In):
            return term.expressions
        if isinstance(term, (exp.EQ, exp.NEQ, exp.GT, exp.GTE, exp.LT, exp.LTE, exp.Like, exp.Is)):
            return [term.expression]
        return []

    def compatible(declared, values):
        if not declared:
            # Legacy validators without a type catalog still support plain
            # equality. Never infer numeric range compatibility from rows.
            return not getattr(meta, "types", None) and isinstance(
                comparison, (exp.EQ, exp.NEQ, exp.In)
            )
        if any(k in declared for k in ("TEXT", "CHAR", "CLOB", "STRING", "DATE", "TIME")):
            return all(isinstance(v, exp.Null) or v.is_string for v in values)
        if re.match(r"^(?:(?:TINY|SMALL|MEDIUM|BIG)?INT|REAL|DEC|NUM|FLOAT|DOUBLE)", declared):
            if isinstance(comparison, exp.Like):
                return False
            return all(
                not v.is_string
                or re.fullmatch(r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?", v.this)
                for v in values
            )
        return False

    def apply_edits(edits):
        result = sql_text
        for start, end, name in sorted(edits, reverse=True):
            result = result[:start] + name + result[end + 1 :]
        return result

    pending = [tree.args["where"].this]
    edits = []
    while pending:
        term = pending.pop()
        if isinstance(term, exp.Paren):
            pending.append(term.this)
            continue
        if isinstance(term, (exp.And, exp.Or)):
            pending.extend((term.expression, term.this))
            continue
        comparison = term.this if isinstance(term, exp.Not) else term
        column = comparison.this
        values = operands(comparison)
        if not isinstance(column, exp.Column) or not values or not all(map(literal, values)):
            if probe(term) is not True:
                return sql_text
            continue

        bindings = [
            alias
            for alias, names in sources.items()
            if (not column.table or role(column.table) == role(alias))
            and any(label(n) == label(column.name) for n, _ in names)
        ]
        if len(bindings) != 1 or len(column.parts) > 2:
            return sql_text
        old_alias = bindings[0]
        has_match = probe(term)
        if has_match is None:
            return sql_text
        if has_match:
            continue

        first, last = column.parts[0].meta, column.this.meta
        if not all("start" in span and "end" in span for span in (first, last)):
            return sql_text
        accepted = False
        # Canonical (visible qualifier, column) order, independent of schema set order.
        for alias in sorted(sources, key=lambda a: (a.casefold(), a)):
            for name, declared in sources[alias]:
                if old_alias == alias and label(name) == label(column.name):
                    continue
                if not compatible(declared, values):
                    continue
                candidate = exp.column(name, table=alias, quoted=True)
                altered = term.copy()
                predicate = altered.this if isinstance(altered, exp.Not) else altered
                predicate.set("this", candidate)
                if probe(altered) is not True:
                    continue
                if column.table:
                    # Preserve whitespace and comments around the separator.
                    change = [
                        (
                            first["start"],
                            first["end"],
                            candidate.args["table"].sql(dialect=dialect),
                        ),
                        (last["start"], last["end"], candidate.this.sql(dialect=dialect)),
                    ]
                else:
                    change = [(last["start"], last["end"], candidate.sql(dialect=dialect))]
                proposed = apply_edits([*edits, *change])
                if not validator.validate_sql(proposed).errors:
                    edits.extend(change)
                    accepted = True
                    break
            if accepted:
                break
        if not accepted:
            return sql_text
    if not edits:
        return sql_text
    # The last validated proposal contains every edit. Test their joint result once.
    result = apply_edits(edits)
    return (
        result
        if _has_rows(executor, result, mysql_candidate=dialect == "mysql") is True
        else sql_text
    )


def correct_sql_using_schema(infer_sql, schema, sql_executor, varify, *, checked_empty=False):
    """
    使用schema信息修正SQL查询

    参数:
        infer_sql: str - 待修正的SQL语句
        schema: dict - 数据库schema信息
        sql_executor - SQL执行器（可以是db_connection或sql_executor对象）
        varify - SQL验证器对象
    """
    dialect = getattr(varify, "dialect", "sqlite")
    if dialect in ("sqlite", "mysql"):
        try:
            return _predicate_alignment(
                infer_sql, schema, sql_executor, varify, dialect, checked_empty=checked_empty
            )
        except (SqlglotError, sqlite3.Error, ValueError, RecursionError):
            return infer_sql
        except (TimeoutError, RuntimeError, ConnectionError):
            if checked_empty:
                raise  # The API distinguishes timeout from other failed probes.
            return infer_sql
    replace_index = 0

    try:
        from postsqlfix.core.alias_normalizer import AliasNormalizer
        from postsqlfix.core.sql_parser import SQLParser

        dialect = getattr(varify, "dialect", "sqlite")
        parser = SQLParser(dialect)
        cqs, error = parser.parse(infer_sql)

        if error or not cqs:
            return infer_sql
        cqs = AliasNormalizer.normalize(cqs)
        formal_sql_dict = {
            "T": cqs.tables,
            "C": cqs.columns,
            "F": cqs.filters,
            "J": cqs.joins,
            "G": cqs.group_by,
            "O": cqs.order_by,
            "L": cqs.limit,
            "alias": list(cqs.aliases),  # Convert set to list
            "Having": cqs.having,
        }
    except Exception:
        return infer_sql

    filter_conditions = formal_sql_dict.get("F", {})  # 改为字典默认值
    tables = formal_sql_dict.get("T", set())

    if not filter_conditions:
        return infer_sql  # 没有过滤条件，返回原始SQL
    conditions_list = []
    if isinstance(filter_conditions, dict):
        conditions_list = []

        def extract_all_conditions(obj):
            if isinstance(obj, dict):
                if "column" in obj and "value" in obj:
                    conditions_list.append(obj)
                elif "conditions" in obj and isinstance(obj["conditions"], list):
                    for condition in obj["conditions"]:
                        extract_all_conditions(condition)
                else:
                    for key, value in obj.items():
                        if isinstance(value, list):
                            for item in value:
                                extract_all_conditions(item)
                        elif isinstance(value, dict):
                            extract_all_conditions(value)
            elif isinstance(obj, list):
                for item in obj:
                    extract_all_conditions(item)

        extract_all_conditions(filter_conditions)
    if not isinstance(conditions_list, list):
        conditions_list = [conditions_list] if conditions_list else []

    if not conditions_list:
        return infer_sql  # 如果没有具体条件，返回原始SQL
    corrected_sql = infer_sql
    total_replacements = 0
    for idx, condition in enumerate(conditions_list):
        if not isinstance(condition, dict):
            continue

        if "value" not in condition or "column" not in condition:
            continue

        try:
            value = condition["value"]
            operator = condition.get("operator", "=")
        except KeyError:
            continue
        matching_columns = find_column(
            schema, operator, value, sql_executor, allowed_tables=list(tables)
        )
        if not matching_columns:
            continue

        flag = 0
        existing_cols = {
            (_safe_lower(fc.get("table")), _safe_lower(fc.get("column")))
            for fc in conditions_list
            if isinstance(fc, dict)
        }
        for matching_column in matching_columns:
            mc_key = (
                _safe_lower(matching_column.get("table")),
                _safe_lower(matching_column.get("column")),
            )
            if mc_key in existing_cols:
                flag = 1
                break

        if flag == 0:
            best_match = None
            best_semantic_match = None
            candidate_info = []
            for i, matching_column in enumerate(matching_columns):
                candidate_info.append(f"{matching_column['table']}.{matching_column['column']}")
                if best_match is None:
                    best_match = matching_column
                if operator in [">", "<", ">=", "<="] and best_semantic_match is None:
                    col_name_lower = _safe_lower(matching_column.get("column"))
                    if any(
                        keyword in col_name_lower
                        for keyword in [
                            "age",
                            "price",
                            "amount",
                            "count",
                            "id",
                            "number",
                            "qty",
                            "quantity",
                            "year",
                            "month",
                            "day",
                        ]
                    ):
                        best_semantic_match = matching_column

            if operator in [">", "<", ">=", "<="] and best_semantic_match:
                best_match = best_semantic_match

            if not best_match:
                continue

            old_patterns = []
            table_or_alias = condition.get("table", "")
            is_alias = False
            for real_table, alias in formal_sql_dict.get("alias", []):
                if table_or_alias == alias:
                    is_alias = True
                    old_patterns.append(f"{alias}.{condition['column']}")
                    break
            if condition.get("table") and not is_alias:
                old_patterns.append(f"{condition['table']}.{condition['column']}")
            old_patterns.append(condition["column"])
            if condition.get("table"):
                old_patterns.append(f'"{condition["table"]}"."{condition["column"]}"')
                old_patterns.append(f"`{condition['table']}`.`{condition['column']}`")
            old_patterns.append(f'"{condition["column"]}"')
            old_patterns.append(f"`{condition['column']}`")
            original_table_ref = condition.get("table", "")
            new_table_ref = best_match["table"]
            for real_table, alias in formal_sql_dict.get("alias", []):
                if real_table == best_match["table"]:
                    if original_table_ref == alias:
                        new_table_ref = alias
                        break
                    elif original_table_ref and real_table == condition.get("table"):
                        new_table_ref = alias
                        break
            if new_table_ref and original_table_ref:
                new_column = f"{new_table_ref}.{best_match['column']}"
            else:
                new_column = best_match["column"]
            if " " in _safe_text(best_match.get("column")):
                if new_table_ref and original_table_ref:
                    new_column = f'{new_table_ref}."{_safe_text(best_match.get("column"))}"'
                else:
                    new_column = f'"{_safe_text(best_match.get("column"))}"'

            replaced = False

            for old_pattern in old_patterns:
                pattern = r"\b" + re.escape(old_pattern) + r"\b"
                where_match = re.search(r"\bWHERE\b", corrected_sql, flags=re.IGNORECASE)
                if where_match:
                    before_where = corrected_sql[: where_match.start()]
                    after_where = corrected_sql[where_match.start() :]
                    temp_after = re.sub(
                        pattern, new_column, after_where, count=1, flags=re.IGNORECASE
                    )
                    if temp_after != after_where:
                        corrected_sql = before_where + temp_after
                        replaced = True
                        break
                else:
                    temp_sql = re.sub(
                        pattern, new_column, corrected_sql, count=1, flags=re.IGNORECASE
                    )
                    if temp_sql != corrected_sql:
                        corrected_sql = temp_sql
                        replaced = True
                        break

            if replaced:
                total_replacements += 1
            else:
                pass
    if total_replacements == 0 and conditions_list:
        for condition in conditions_list:
            value = condition["value"]
            operator = condition.get("operator", "=")

    try:
        msg = None
        if hasattr(sql_executor, "cursor"):
            cursor = sql_executor.cursor()
            cursor.execute(corrected_sql)
            msg = cursor.fetchone()
        elif hasattr(sql_executor, "execute"):
            result, error = candidate_response(sql_executor, corrected_sql)
            if error:
                raise Exception(error)
            msg = result[0] if result else None
        else:
            return infer_sql

        if msg is not None:
            if corrected_sql != infer_sql and varify.validate_sql(corrected_sql).errors:
                return infer_sql
            replace_index += 1
            return corrected_sql
        else:
            return infer_sql

    except Exception:
        if total_replacements > 0:
            return infer_sql
        return infer_sql
