from itertools import product
from typing import Dict, List, Set, Tuple

from postsqlfix.core.cqs import FormalSchema


class ForeignKeyPathFinder:
    def __init__(self, schema: FormalSchema):
        self.schema = schema
        self.fk_graph, self.edge_details = schema.build_fk_graph()
        self.fk_lookup = self._build_fk_lookup()
        self._mysql_edges = None

    def mysql_join_fragments(self, path, existing_tables):
        """Expand each hop into its declared key pairs, in either traversal direction.

        A table path is not an FK witness: two keys can have different roles.
        Start at the last already-visible source, without adding a detour.
        """
        if len(path) < 2 or path[0] not in existing_tables or path[-1] in existing_tables:
            return
        if self._mysql_edges is None:
            edges = {}
            for a, b in self.schema.foreign_keys:
                if self.schema.supports_fk((a, b)):
                    for src, dst in ((a, b), (b, a)):
                        edges.setdefault((src[0], dst[0]), set()).add((a, b))
            self._mysql_edges = edges
        start = max(i for i, t in enumerate(path) if t in existing_tables)
        pools = [
            sorted(self._mysql_edges.get((src, dst), ()))
            for src, dst in zip(path[start:], path[start + 1 :])
        ]

        def quote(name):
            return "`" + name.replace("`", "``") + "`"

        for route in product(*pools):
            yield " ".join(
                f"INNER JOIN {quote(table)} ON {quote(a)}.{quote(x)} = {quote(b)}.{quote(y)}"
                for table, ((a, x), (b, y)) in zip(path[start + 1 :], route)
            )

    def find_paths(self, start_table: str, end_table: str, max_depth: int = 4) -> List[List[str]]:

        all_paths = []

        def dfs(current: str, target: str, path: List[str], visited: Set[str]):
            if len(path) > max_depth:
                return

            if current == target:
                all_paths.append(path[:])
                return

            for neighbor in self.fk_graph.get(current, set()):
                if neighbor not in visited:
                    visited.add(neighbor)
                    path.append(neighbor)
                    dfs(neighbor, target, path, visited)
                    path.pop()
                    visited.remove(neighbor)

        visited = {start_table}
        dfs(start_table, end_table, [start_table], visited)

        return all_paths

    def generate_join_sql(self, path: List[str], existing_tables: Set[str]) -> str:

        if len(path) < 2:
            return ""

        join_segments = []
        existing_tables_lower = {t.lower() for t in existing_tables}

        for i in range(len(path) - 1):
            current_table = path[i]
            next_table = path[i + 1]
            if next_table.lower() not in existing_tables_lower:
                is_current_table_known = current_table.lower() in existing_tables_lower or any(
                    current_table in segment for segment in join_segments
                )

                if not is_current_table_known:
                    continue

                join_condition_info = self.fk_lookup.get((current_table, next_table))
                if not join_condition_info:
                    join_condition_info = self.fk_lookup.get((next_table, current_table))

                if join_condition_info:
                    from_tbl, from_col = (
                        join_condition_info["from_table"],
                        join_condition_info["from_col"],
                    )
                    to_tbl, to_col = join_condition_info["to_table"], join_condition_info["to_col"]
                    from_tbl_q, from_col_q = (
                        self._quote_identifier(from_tbl),
                        self._quote_identifier(from_col),
                    )
                    to_tbl_q, to_col_q = (
                        self._quote_identifier(to_tbl),
                        self._quote_identifier(to_col),
                    )
                    table_to_join_q = self._quote_identifier(next_table)

                    join_segments.append(
                        f"INNER JOIN {table_to_join_q} ON {from_tbl_q}.{from_col_q} = {to_tbl_q}.{to_col_q}"
                    )
                else:
                    return ""

        return " ".join(join_segments)

    def _build_fk_lookup(self) -> Dict[Tuple[str, str], Dict]:

        fk_lookup = {}
        for (child_table, child_col), (parent_table, parent_col) in self.schema.foreign_keys:
            if not all([child_table, child_col, parent_table, parent_col]):
                continue
            fk_info = {
                "from_table": child_table,
                "from_col": child_col,
                "to_table": parent_table,
                "to_col": parent_col,
            }
            fk_lookup[(child_table, parent_table)] = fk_info
            fk_lookup[(parent_table, child_table)] = fk_info
        return fk_lookup

    @staticmethod
    def _quote_identifier(name: str) -> str:

        if not isinstance(name, str) or not name:
            raise ValueError(f"Invalid identifier for quoting: {name!r}")
        if name.startswith("`") and name.endswith("`"):
            return name
        if name.startswith('"') and name.endswith('"'):
            return name
        return f"`{name}`"
