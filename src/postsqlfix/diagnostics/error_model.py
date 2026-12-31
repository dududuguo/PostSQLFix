from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Dict, List, Optional


class ErrorLevel(Enum):
    ERROR = "error"
    WARNING = "warning"
    INFO = "info"


NON_ACTIONABLE_TYPES = frozenset({"DIVISION_BY_ZERO_RISK", "FUNCTION_INCOMPATIBLE"})


@dataclass
class ValidationError:
    """统一的验证错误模型 - 对应原_format_error逻辑"""

    layer: str  # 'alpha', 'beta', 'gamma'
    error_type: str  # 'COLUMN_NOT_FOUND', 'TABLE_NOT_FOUND', 'JOIN_CONNECTIVITY_ERROR'
    component: str  # 'SELECT', 'WHERE', 'JOIN', 'ORDER_BY'
    message: str
    suggestion: Optional[str] = None
    level: ErrorLevel = ErrorLevel.ERROR
    fix_action: Optional[str] = None  # 'REPLACE', 'ADD', 'REMOVE'
    target: Optional[str] = None  # 要修改的对象
    replacement: Optional[str] = None  # 建议的替换值
    candidates: List[str] = field(default_factory=list)  # 候选项列表
    context: Dict[str, Any] = field(default_factory=dict)

    def to_prompt(self) -> str:
        """转换为LLM友好的提示格式"""
        prompt = f"{self.error_type} in {self.component}: {self.message}"
        if self.context.get("lookup_plans"):
            return prompt + "\n" + self.suggestion
        if self.error_type == "GROUP_BY_INCONSISTENCY" and self.context:
            is_pk = self.context.get("is_primary_key", False)
            has_agg = self.context.get("has_aggregation", False)
            column = self.context.get("column", self.replacement)
            table = self.context.get("table", "")

            if is_pk and has_agg:
                prompt += f"\n   WARNING: '{column}' is a PRIMARY KEY"
                prompt += "\n   Adding it to GROUP BY will cause DEGENERATE_AGGREGATION"
                prompt += "\n   (grouping by primary key = grouping by every row = aggregation becomes meaningless)"
                prompt += "\n"
                prompt += "\n  RECOMMENDED SOLUTIONS:"
                if table:
                    prompt += f"\n   1. Wrap with aggregate: MAX({table}.{column}) or MIN({table}.{column})"
                else:
                    prompt += f"\n   1. Wrap with aggregate: MAX({column}) or MIN({column})"
                prompt += f"\n   2. Remove '{column}' from SELECT (if not essential)"
                prompt += f"\n   3. DO NOT add '{column}' to GROUP BY"
                return prompt
        if self.fix_action and self.target:
            if self.error_type == "COLUMN_AMBIGUOUS" and len(self.candidates) > 1:
                prompt += f"\nQualify '{self.target}' using the source intended by the question."
            elif self.fix_action == "REPLACE" and self.replacement:
                prompt += f"\nSOLUTION: REPLACE '{self.target}' WITH '{self.replacement}'"
            elif self.fix_action == "REPLACE" and not self.replacement:
                prompt += "\n\n** NO AUTOMATIC FIX AVAILABLE **"
                prompt += f"\nColumn '{self.target}' does not exist in the specified table."
                prompt += "\n\nYou MUST search the FULL DATABASE SCHEMA above to find:"
                prompt += "\n  1. A column with SIMILAR MEANING (e.g., 'salary' might be 'A11' or 'avg_salary' in another table)"
                prompt += "\n  2. The column may be in a DIFFERENT TABLE — use JOIN to access it"
                prompt += "\n  3. Do NOT invent/hallucinate tables that don't exist in the schema"
                prompt += "\n  4. If no matching column exists anywhere, keep the original reference unchanged"
            elif self.fix_action == "MANUAL_FIX":
                prompt += "\n\n** MANUAL FIX REQUIRED **"
                prompt += f"\nColumn '{self.target}' does not exist."
                prompt += (
                    "\nSearch the FULL DATABASE SCHEMA above for a semantically equivalent column."
                )
                prompt += "\nThe column may be in a different table — add JOIN if needed."
                prompt += "\nDo NOT invent tables that don't exist in the schema."
            elif self.fix_action == "ADD_JOIN" and self.replacement:
                is_subquery = self.context.get("is_subquery", False)

                if is_subquery:
                    prompt += "\n\n **CRITICAL - SUBQUERY COLUMN REFERENCE**:"
                    prompt += "\nThis column is used INSIDE a subquery, not in the main query."
                    prompt += "\nYou CANNOT add JOIN to the outer query - it won't help!"
                    prompt += "\n\n **CORRECT FIX OPTIONS**:"
                    prompt += "\n\nOption 1: Convert to nested subquery with JOINs"
                    prompt += (
                        "\nReplace the IN clause with a subquery that includes necessary JOINs."
                    )
                    prompt += "\n\nOption 2: Use multiple nested subqueries"
                    prompt += "\nBreak down the condition into multiple correlated subqueries."
                    prompt += f"\n\nSuggested JOIN path: {self.replacement}"
                    prompt += "\n\nConcrete Example:"
                    prompt += "\n  If your SQL has:"
                    prompt += "\n    WHERE link_to_event IN (SELECT event_id FROM event WHERE ...)"
                    prompt += "\n  "
                    prompt += "\n  You need to change it to access both budget and event tables."
                    prompt += (
                        "\n  Consider rewriting the WHERE condition to use nested subqueries that"
                    )
                    prompt += "\n  traverse the foreign key relationships: expense → budget → event"
                else:
                    parts = self.target.split(".") if self.target else []
                    src_table = parts[0] if len(parts) == 2 else ""
                    col_name = parts[1] if len(parts) == 2 else self.target or ""
                    concrete_fix = ""
                    if self.candidates and src_table:
                        import re as _re

                        direct_source_paths = []
                        fallback_paths = []
                        for path in self.candidates:
                            if src_table.lower() not in path.lower():
                                continue
                            join_count = len(_re.findall(r"\bJOIN\b", path, _re.IGNORECASE))
                            path_info = (join_count, len(path), path)
                            if _re.search(
                                rf"ON\s+`?{_re.escape(src_table)}`?\.", path, _re.IGNORECASE
                            ):
                                direct_source_paths.append(path_info)
                            else:
                                fallback_paths.append(path_info)

                        for _, _, path in sorted(direct_source_paths or fallback_paths):
                            table_match = _re.search(r"JOIN\s+`?(\w+)`?\s+ON", path, _re.IGNORECASE)
                            if table_match:
                                intermediate = table_match.group(1)
                                concrete_fix = "\n\nCONCRETE FIX (step by step):"
                                concrete_fix += (
                                    f"\n  1. REMOVE the invalid JOIN: ON ... {self.target} ..."
                                )
                                concrete_fix += f"\n  2. ADD: {path}"
                                concrete_fix += f"\n  3. CHANGE '{self.target}' to '{intermediate}.{col_name}' everywhere in the SQL"
                                concrete_fix += f"\n  4. Reconnect to the original target table using '{intermediate}.{col_name}'"
                                break

                    prompt += "\n\n** INVALID COLUMN REFERENCE **"
                    prompt += (
                        f"\n'{self.target}' does NOT exist. Column '{col_name}' is in other tables."
                    )
                    prompt += "\nYou MUST:"
                    prompt += f"\n  1. CHANGE '{self.target}' in the JOIN ON condition"
                    prompt += f"\n  2. Add the intermediate table that has '{col_name}'"
                    prompt += "\n  3. Connect tables through the intermediate table"
                    if concrete_fix:
                        prompt += concrete_fix
            elif self.fix_action == "ADD" and self.replacement:
                prompt += f"\nSOLUTION: ADD {self.replacement}"
            elif self.fix_action == "REMOVE":
                prompt += f"\nSOLUTION: REMOVE {self.target}"
        elif self.suggestion:
            if "In table" in self.suggestion and ":" in self.suggestion:
                import re

                match = re.search(r"In table '([^']+)': (.+)", self.suggestion)
                if match:
                    table_name = match.group(1)
                    column_name = match.group(2).strip()

                    if " " in column_name:
                        prompt += f" SOLUTION: Use {table_name}.'{column_name}' (column names with spaces need quotes)"
                    else:
                        prompt += f" SOLUTION: Use {table_name}.{column_name}"
                else:
                    prompt += f" Hint: {self.suggestion}"
            else:
                prompt += f" Hint: {self.suggestion}"
        if self.candidates:
            formatted: List[str] = []
            for candidate in self.candidates:
                if (
                    candidate
                    and "." in candidate
                    and " " not in candidate
                    and "\n" not in candidate
                    and "(" not in candidate
                ):
                    table, column = candidate.split(".", 1)
                    candidate = "'" + table + "'." + "'" + column + "'"
                else:
                    candidate = "'" + candidate + "'"
                formatted.append(candidate)
            prompt += f"\nAvailable options: {', '.join(formatted)}"

        return prompt

    def __str__(self) -> str:
        return self.to_prompt()


@dataclass
class ValidationResult:
    """验证结果容器"""

    query: str = ""
    errors: List[ValidationError] = field(default_factory=list)
    warnings: List[ValidationError] = field(default_factory=list)

    def is_valid(self) -> bool:
        """是否通过验证"""
        return len(self.errors) == 0

    def has_errors(self) -> bool:
        return len(self.errors) > 0

    def add_error(self, error: ValidationError):
        if error.level == ErrorLevel.ERROR:
            self.errors.append(error)
        elif error.level == ErrorLevel.WARNING:
            self.warnings.append(error)

    def merge(self, other: "ValidationResult"):
        """合并另一个验证结果"""
        self.errors.extend(other.errors)
        self.warnings.extend(other.warnings)

    def to_prompt_list(self) -> List[str]:
        """转换为LLM提示列表"""
        return [err.to_prompt() for err in self.errors]
