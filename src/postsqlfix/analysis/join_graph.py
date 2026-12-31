from collections import defaultdict, deque
from typing import Dict, List, Optional, Set, Tuple

from postsqlfix.analysis.fk_path_finder import ForeignKeyPathFinder
from postsqlfix.core.cqs import CQS, FormalSchema


class JoinConnectivityAnalyzer:
    def __init__(self, schema: FormalSchema):
        self.schema = schema

    def get_valid_connections(
        self, joins: Set[Tuple], validate: bool = True
    ) -> Dict[str, Set[str]]:

        connections = defaultdict(set)

        for join_condition in joins:
            try:
                if len(join_condition) < 4:
                    continue

                join_type, left_condition, operator, right_condition = join_condition[:4]

                left_table = (
                    left_condition[0]
                    if isinstance(left_condition, (list, tuple)) and len(left_condition) > 0
                    else None
                )
                left_column = (
                    left_condition[1]
                    if isinstance(left_condition, (list, tuple)) and len(left_condition) > 1
                    else None
                )
                right_table = (
                    right_condition[0]
                    if isinstance(right_condition, (list, tuple)) and len(right_condition) > 0
                    else None
                )
                right_column = (
                    right_condition[1]
                    if isinstance(right_condition, (list, tuple)) and len(right_condition) > 1
                    else None
                )
                valid_join = True
                if validate:
                    left_valid = left_column in self.schema.columns.get(left_table, set())
                    right_valid = right_column in self.schema.columns.get(right_table, set())
                    valid_join = left_valid and right_valid

                if valid_join and left_table and right_table:
                    connections[left_table].add(right_table)
                    connections[right_table].add(left_table)
                else:
                    pass

            except Exception:
                continue

        return connections

    def find_disconnected_components(
        self, tables: Set[str], connections: Dict[str, Set[str]]
    ) -> List[Set[str]]:

        visited = set()
        components = []

        def bfs(start_table: str) -> Set[str]:
            component = set()
            queue = deque([start_table])
            visited.add(start_table)

            while queue:
                current = queue.popleft()
                component.add(current)

                for neighbor in connections.get(current, set()):
                    if neighbor in tables and neighbor not in visited:
                        visited.add(neighbor)
                        queue.append(neighbor)

            return component

        for table in tables:
            if table not in visited:
                component = bfs(table)
                if component:
                    components.append(component)

        return components

    def detect_missing_joins(self, cqs: CQS) -> Optional[List[List[str]]]:

        all_missing_paths = []
        main_query_paths = self._detect_missing_joins_single_query(cqs.tables, cqs.joins)
        if main_query_paths:
            all_missing_paths.extend(main_query_paths)
        if cqs.ctes:
            for cte_name, cte_cqs in cqs.ctes.items():
                cte_paths = self.detect_missing_joins(cte_cqs)  # Recursive call
                if cte_paths:
                    all_missing_paths.extend(cte_paths)

        return all_missing_paths if all_missing_paths else None

    def _detect_missing_joins_single_query(
        self, tables: Set[str], joins: Set[Tuple]
    ) -> Optional[List[List[str]]]:

        physical_tables = {table for table in tables if table in self.schema.tables}

        if len(physical_tables) <= 1:
            return None

        current_connections = self.get_valid_connections(joins, validate=True)
        disconnected_components = self.find_disconnected_components(
            physical_tables, current_connections
        )

        if len(disconnected_components) <= 1:
            return None
        all_missing_paths = []
        path_finder = ForeignKeyPathFinder(self.schema)

        for i in range(len(disconnected_components)):
            for j in range(i + 1, len(disconnected_components)):
                comp1 = disconnected_components[i]
                comp2 = disconnected_components[j]

                component_paths = []
                for table1 in comp1:
                    for table2 in comp2:
                        paths = path_finder.find_paths(table1, table2, max_depth=4)
                        if paths:
                            component_paths.extend(paths)

                if component_paths:
                    all_missing_paths.extend(component_paths)

        return all_missing_paths if all_missing_paths else None
