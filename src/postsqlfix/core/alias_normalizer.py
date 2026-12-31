from typing import Dict

from postsqlfix.core.cqs import CQS


class AliasNormalizer:
    """别名规范化器 - 对应replace_aliases_in_sql_structure"""

    @staticmethod
    def normalize(cqs: CQS) -> CQS:
        """将CQS中的所有别名替换为真实表名（包括CTE递归处理）"""
        if cqs.ctes:
            normalized_ctes = {}
            for cte_name, cte_cqs in cqs.ctes.items():
                normalized_ctes[cte_name] = AliasNormalizer.normalize(cte_cqs)
            cqs.ctes = normalized_ctes
        if not cqs.aliases:
            return cqs

        alias_map = cqs.get_alias_map()
        normalized_columns = set()
        for table, column in cqs.columns:
            real_table = alias_map.get(table, table)
            normalized_columns.add((real_table, column))
        cqs.columns = normalized_columns
        normalized_joins = set()
        for join_item in cqs.joins:
            if isinstance(join_item, tuple) and len(join_item) >= 4:
                join_type, left_side, operator, right_side = join_item[:4]
                if isinstance(left_side, tuple) and len(left_side) == 2:
                    left_table, left_col = left_side
                    left_table = alias_map.get(left_table, left_table)
                    left_side = (left_table, left_col)
                if isinstance(right_side, tuple) and len(right_side) == 2:
                    right_table, right_col = right_side
                    right_table = alias_map.get(right_table, right_table)
                    right_side = (right_table, right_col)

                normalized_joins.add((join_type, left_side, operator, right_side))
            else:
                normalized_joins.add(join_item)
        cqs.joins = normalized_joins
        AliasNormalizer._normalize_filter_dict(cqs.filters, alias_map)
        normalized_groups = set()
        for group_item in cqs.group_by:
            if isinstance(group_item, tuple) and len(group_item) == 2:
                table, column = group_item
                table = alias_map.get(table, table)
                normalized_groups.add((table, column))
            else:
                normalized_groups.add(group_item)
        cqs.group_by = normalized_groups
        normalized_orders = set()
        for order_item in cqs.order_by:
            if isinstance(order_item, tuple) and len(order_item) >= 2:
                table = order_item[0]
                column = order_item[1]
                table = alias_map.get(table, table)

                if len(order_item) == 3:
                    direction = order_item[2]
                    normalized_orders.add((table, column, direction))
                else:
                    normalized_orders.add((table, column))
            else:
                normalized_orders.add(order_item)
        cqs.order_by = normalized_orders

        return cqs

    @staticmethod
    def _normalize_filter_dict(filter_dict: Dict, alias_map: Dict[str, str]):
        """递归规范化过滤条件中的表名"""
        pending = [filter_dict]
        while pending:
            node = pending.pop()
            if isinstance(node, list):
                pending.extend(node)
            elif isinstance(node, dict):
                if "table" in node:
                    node["table"] = alias_map.get(node["table"], node["table"])
                pending.extend(node.values())
