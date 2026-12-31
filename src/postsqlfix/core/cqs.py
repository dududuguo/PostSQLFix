from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any, Dict, List, Optional, Set, Tuple

if TYPE_CHECKING:
    from postsqlfix.diagnostics.dialect.loader import DialectConfig

_ASCII_FOLD = str.maketrans("ABCDEFGHIJKLMNOPQRSTUVWXYZ", "abcdefghijklmnopqrstuvwxyz")


def sqlite_name(name: str) -> str:
    return name.translate(_ASCII_FOLD)


@dataclass
class CQS:
    """Canonical Query Structure - 映射原有的formal_sql字典"""

    tables: Set[str] = field(default_factory=set)  # T
    columns: Set[Tuple[Optional[str], str]] = field(
        default_factory=set
    )  # C: (table, column) - ALL columns
    select_columns: Set[Tuple[Optional[str], str]] = field(
        default_factory=set
    )  # SELECT clause columns only
    joins: Set[Tuple] = field(default_factory=set)  # J
    filters: Dict[str, Any] = field(default_factory=dict)  # F
    group_by: Set[Tuple[Optional[str], str]] = field(default_factory=set)  # G
    having: Dict[str, Any] = field(default_factory=dict)
    order_by: Set[Tuple] = field(default_factory=set)  # O
    limit: Optional[int] = None  # L
    aliases: Set[Tuple[str, str]] = field(default_factory=set)  # (real_table, alias)
    select_aliases: Dict[str, bool] = field(default_factory=dict)  # {alias_name: is_aggregate}
    subqueries: List["CQS"] = field(default_factory=list)
    ctes: Dict[str, "CQS"] = field(default_factory=dict)  # {cte_name: cte_query}
    sql_string: Optional[str] = None

    def get_alias_map(self) -> Dict[str, str]:
        """获取 alias -> real_table 的映射"""
        return {alias: real for real, alias in self.aliases}

    def get_reverse_alias_map(self) -> Dict[str, str]:
        """获取 real_table -> alias 的映射"""
        return {real: alias for real, alias in self.aliases}

    def resolve_table(self, table_or_alias: str) -> str:
        """解析别名到真实表名"""
        alias_map = self.get_alias_map()
        return alias_map.get(table_or_alias, table_or_alias)

    @classmethod
    def from_dict(cls, formal_sql: Dict) -> "CQS":
        """从现有的formal_sql字典构造CQS对象"""
        return cls(
            tables=formal_sql.get("T", set()),
            columns=formal_sql.get("C", set()),
            joins=formal_sql.get("J", set()),
            filters=formal_sql.get("F", {}),
            group_by=formal_sql.get("G", set()),
            having=formal_sql.get("Having", {}),
            order_by=formal_sql.get("O", set()),
            limit=formal_sql.get("L"),
            aliases=formal_sql.get("alias", set()),
            subqueries=formal_sql.get("subqueries", []),
        )


@dataclass
class FormalSchema:
    """形式化Schema - 映射原有的formal_schema字典"""

    tables: Set[str]  # Tabs
    columns: Dict[str, Set[str]]  # Cols: {table: {columns}}
    primary_keys: Dict[str, Set[str]]  # PKs
    foreign_keys: List[Tuple[Tuple[str, str], Tuple[str, str]]]  # FKs
    types: Dict[Tuple[str, str], str]  # Types
    lower_case_table_names: int = 0
    # Snapshot evidence for optional lookups, kept separate from declared FKs.
    lookup_edges: tuple = ()
    # Complete determinants per table, including UNIQUE NOT NULL keys.
    # Absent entry means the metadata was not collected.
    grouping_keys: dict = field(default_factory=dict)
    # Preserve catalog order for SELECT * when the loader supplies it.
    column_order: dict = field(default_factory=dict)
    # None means no constraint grouping was supplied by the caller.
    single_column_fks: Optional[frozenset] = None
    # {table: [(key, nullable columns)]} for tables with a nullable UNIQUE key.
    # NULL can repeat there. This only withholds diagnostics. It grants no edit
    # and does not make the metadata of the table complete.
    nullable_keys: dict = field(default_factory=dict)
    # UNIQUE indexes on a prefix or an expression, {table: {index}}, for the record.
    unused_indexes: dict = field(default_factory=dict)
    # Generated columns as {table: {column: columns that it reads}}.
    generated: dict = field(default_factory=dict)
    # Snapshot-only, two-column menus. Not FK, grouping or ON rewrite evidence.
    composite_lookups: tuple = ()
    # Scoped ON edit restrictions and read-only ranking evidence, never FKs.
    endpoint_roles: tuple = ()
    # Snapshot evidence scoped to a particular requested field, never an FK.
    field_lookups: tuple = ()
    # Terminal source choices only. No FK, grouping or general rewrite authority.
    source_roles: tuple = ()
    # Membership evidence for terminal group-level aggregate edits only.
    joint_measures: tuple = ()
    related_filters: tuple = ()
    # Exact, terminal source-local projections only. Never an FK or a grouping determinant.
    source_extensions: tuple = ()
    # Group-level fact membership, never a source-local field or FK.
    scoped_measures: tuple = ()
    # Only select an existing singleton lookup. Never add an edge or edit grant.
    lookup_confirmations: tuple = ()
    sqlite_dqs: bool = False
    sqlite_names: bool = False
    # Raw catalog evidence for diagnostics. Never expand the planner's grouping_keys.
    unique_indexes: tuple | None = None
    generated_columns: tuple | None = None
    functions: frozenset[str] | None = None
    diagnostic_keys: dict | None = field(default=None, repr=False)
    dialect_config: Optional["DialectConfig"] = field(default=None, repr=False, compare=False)
    dialect_metadata: dict = field(default_factory=dict, repr=False)

    @property
    def group_determinants(self):
        """Only grouping diagnostics can use the extra UNIQUE evidence."""
        return self.grouping_keys if self.diagnostic_keys is None else self.diagnostic_keys

    @classmethod
    def from_connection(cls, connection, *, dialect: str, tables=None):
        """Snapshot a live database. The caller keeps ownership of the connection."""
        from postsqlfix.analysis.live_schema import read_schema

        return read_schema(connection, dialect, tables)

    def supports_fk(self, edge) -> bool:
        """Require a complete FK column and a unique referenced key."""
        if edge not in self.foreign_keys:
            return False
        if self.single_column_fks is not None and edge not in self.single_column_fks:
            return False
        table, column = edge[1]
        if set(self.primary_keys.get(table, ())) == {column}:
            return True
        return self.single_column_fks is not None and any(
            key == {column.casefold()} for key in self.grouping_keys.get(table, ())
        )

    def table_key(self, table: str) -> str:
        """Resolve catalog spelling only on servers with case-insensitive table names."""
        if not table or table in self.tables:
            return table
        if self.sqlite_names:
            matches = [t for t in self.tables if sqlite_name(t) == sqlite_name(table)]
            return matches[0] if len(matches) == 1 else table
        if not self.lower_case_table_names:
            return table
        folded = table.lower()
        if folded in self.tables:
            return folded
        return next((t for t in self.tables if t.lower() == folded), table)

    def has_table(self, table: str) -> bool:
        return self.table_key(table) in self.tables

    def has_column(self, table: str, column: str) -> bool:
        if self.sqlite_names:
            return any(
                sqlite_name(c) == sqlite_name(column)
                for c in self.columns.get(self.table_key(table), ())
            )
        return column in self.columns.get(self.table_key(table), set())

    def get_column_type(self, table: str, column: str) -> Optional[str]:
        return self.types.get((self.table_key(table), column))

    def build_fk_graph(self) -> Tuple[Dict[str, Set[str]], Dict[Tuple[str, str], Tuple[str, str]]]:
        """构建FK无向图( 复用原逻辑 )"""
        from collections import defaultdict

        graph = defaultdict(set)
        edge_details = {}

        for (src_table, src_col), (tgt_table, tgt_col) in self.foreign_keys:
            if not all([src_table, src_col, tgt_table, tgt_col]):
                continue
            graph[src_table].add(tgt_table)
            graph[tgt_table].add(src_table)

            edge_details[(src_table, tgt_table)] = (src_col, tgt_col)
            edge_details[(tgt_table, src_table)] = (tgt_col, src_col)

        return graph, edge_details
