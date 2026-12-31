"""
CTE Repair Strategy Module

Handles CTE-specific repair operations including:
- Circular reference resolution
- Unused CTE removal
- Undefined CTE reference fixing
- Internal structure repair within CTEs
"""

from typing import Dict, List, Optional, Tuple

from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES, ValidationError


class CTERepairStrategy:
    """Strategies for repairing CTE-related errors"""

    @staticmethod
    def categorize_cte_errors(errors: List[ValidationError]) -> Dict[str, List[ValidationError]]:
        """Categorize CTE errors by type for targeted repair

        Returns:
            {
                'circular': [errors],
                'unused': [errors],
                'undefined': [errors],
                'internal': [errors],  # GROUP BY, HAVING, etc. within CTE
                'other': [errors]
            }
        """
        categories = {"circular": [], "unused": [], "undefined": [], "internal": [], "other": []}

        for error in errors:
            if error.error_type == "CTE_CIRCULAR_REFERENCE":
                categories["circular"].append(error)
            elif error.error_type == "CTE_UNUSED":
                categories["unused"].append(error)
            elif error.error_type == "CTE_UNDEFINED_REFERENCE":
                categories["undefined"].append(error)
            elif "In CTE" in error.message:
                categories["internal"].append(error)
            else:
                categories["other"].append(error)

        return categories

    @staticmethod
    def build_repair_prompt_for_circular_reference(
        sql: str, error: ValidationError, schema_str: str, dialect: str
    ) -> str:
        """Build LLM prompt for circular CTE reference repair

        Strategy:
        1. Explain the circular dependency
        2. Ask LLM to analyze which CTE should reference base tables
        3. Guide to break the cycle by using base tables instead
        """
        cycle_info = error.message  # e.g., "cte1 -> cte2 -> cte1"

        return f"""# Database Schema ({dialect}):
{schema_str}
```sql
{sql}
```
{error.message}
You have a circular dependency in CTEs: {cycle_info}
This creates an infinite loop where CTEs reference each other in a cycle.
1. Analyze the cycle path to identify which CTE should be the "base" (closest to actual tables)
2. Break the cycle by making the base CTE query from actual database tables instead of other CTEs
3. Ensure each CTE either:
   - Queries from actual database tables, OR
   - Queries from a previously defined CTE (no backwards references)
WITH
    cte1 AS (SELECT * FROM cte2),
    cte2 AS (SELECT * FROM cte1)
SELECT * FROM cte1
WITH
    cte1 AS (SELECT * FROM base_table WHERE condition),
    cte2 AS (SELECT * FROM cte1 WHERE other_condition)
SELECT * FROM cte2
Rewrite the SQL to break the circular dependency. Output ONLY the corrected SQL.
"""

    @staticmethod
    def build_repair_prompt_for_unused_cte(
        sql: str, errors: List[ValidationError], schema_str: str, dialect: str
    ) -> str:
        """Build LLM prompt for unused CTE removal

        Strategy:
        1. Identify all unused CTEs
        2. Simple removal (safe operation)
        3. Ask LLM to confirm before removing in case user intended to use them
        """
        unused_ctes = [e.message.split("'")[1] for e in errors if "CTE_UNUSED" in e.error_type]

        return f"""# Database Schema ({dialect}):
{schema_str}
```sql
{sql}
```
The following CTEs are defined but never used:
{", ".join(unused_ctes)}
Option 1: Remove unused CTEs (if they were added by mistake)
Option 2: Use the CTEs in the main query (if they were intended to be used)
Analyze the query intent and either:
1. Remove the unused CTEs if they seem unnecessary, OR
2. Incorporate them into the main query if they serve a purpose

Output ONLY the corrected SQL.
"""

    @staticmethod
    def build_repair_prompt_for_undefined_cte(
        sql: str, error: ValidationError, schema_str: str, dialect: str
    ) -> str:
        """Build LLM prompt for undefined CTE reference

        Strategy:
        1. Identify the undefined CTE name
        2. Check if it's a typo (should reference another CTE)
        3. Or if it should be a table name instead
        4. Or if a new CTE should be created
        """
        cte_name = error.message.split("'")[1] if "'" in error.message else "unknown"

        return f"""# Database Schema ({dialect}):
{schema_str}
```sql
{sql}
```
{error.message}
The query references a CTE named '{cte_name}' that is not defined in the WITH clause.
1. Typo in CTE name (should reference a different defined CTE)
2. Should reference an actual database table instead of a CTE
3. Missing CTE definition that should be added
1. Check if '{cte_name}' is similar to any defined CTE names (typo fix)
2. Check if '{cte_name}' matches any table names in schema (should use table)
3. If neither, determine if a new CTE definition should be added
Fix the undefined CTE reference by either:
- Correcting the CTE name to match an existing CTE
- Changing it to reference a database table
- Adding the missing CTE definition

Output ONLY the corrected SQL.
"""

    @staticmethod
    def build_repair_prompt_for_internal_cte_errors(
        sql: str,
        errors: List[ValidationError],
        schema_str: str,
        dialect: str,
        missing_join_paths: Optional[List[str]] = None,
    ) -> str:
        """Build LLM prompt for internal CTE structure errors

        Strategy:
        1. Extract which CTE has the issue and what the issue is
        2. Provide standard repair guidance but emphasize the CTE context
        3. Include JOIN path suggestions if missing JOINs detected
        4. Ensure other CTEs are not affected
        """
        cte_errors = {}
        for error in errors:
            if "In CTE '" in error.message:
                cte_name = error.message.split("In CTE '")[1].split("'")[0]
                if cte_name not in cte_errors:
                    cte_errors[cte_name] = []
                cte_errors[cte_name].append(error)

        def _format_error_details(error: ValidationError) -> List[str]:
            details = [f"  - {error.message}"]

            if error.fix_action == "ADD_JOIN" and error.candidates:
                details.append("    Suggested JOIN paths:")
                for idx, candidate in enumerate(error.candidates[:3], 1):
                    details.append(f"      {idx}. {candidate}")
            elif error.suggestion:
                details.append(f"    Suggested fix: {error.suggestion}")

            if getattr(error, "context", None):
                if error.context.get("is_subquery"):
                    details.append(
                        "    Context: This error occurs inside a subquery scope. Fix the subquery body instead of the outer query."
                    )

            return details

        errors_by_cte = "\n".join(
            [
                f"\n## CTE '{cte_name}':\n"
                + "\n".join(line for e in errs for line in _format_error_details(e))
                for cte_name, errs in cte_errors.items()
            ]
        )
        join_suggestions = ""
        if missing_join_paths:
            join_suggestions = "\n\n# Missing JOIN Paths Detected:\n"
            join_suggestions += "The following JOIN paths can connect your disconnected tables:\n"
            for i, path in enumerate(missing_join_paths[:3], 1):
                join_suggestions += f"{i}. {path}\n"
            join_suggestions += "\nUse these JOIN paths to connect tables inside your CTEs.\n"

        internal_join_hints = []
        for error in errors:
            if error.fix_action == "ADD_JOIN" and error.candidates:
                for candidate in error.candidates[:3]:
                    if candidate not in internal_join_hints:
                        internal_join_hints.append(candidate)
        if internal_join_hints:
            join_suggestions += "\n# JOIN Paths Derived From Validation Errors:\n"
            for idx, candidate in enumerate(internal_join_hints[:5], 1):
                join_suggestions += f"{idx}. {candidate}\n"
            join_suggestions += "\nPrefer these JOIN paths when fixing the problematic CTE body.\n"

        return f"""# Database Schema ({dialect}):
{schema_str}
```sql
{sql}
```
{errors_by_cte}
{join_suggestions}
One or more CTEs have internal structure issues (JOIN connectivity, GROUP BY, HAVING, ORDER BY, etc.)
1. Fix each CTE's internal structure independently
2. Common issues:
   - **Missing JOINs**: Tables not properly connected (use the suggested JOIN paths above)
   - Non-aggregate columns not in GROUP BY
   - HAVING referencing non-grouped columns
   - ORDER BY referencing unavailable columns
   - Column not found errors (check table has the column, or use correct JOIN path)
3. DO NOT modify other correctly defined CTEs
4. Preserve the CTE dependencies and references
5. If an error is inside a subquery, repair the subquery body instead of adding JOINs only to the outer query
Fix the internal structure errors within the problematic CTEs.
Output ONLY the corrected SQL with all CTEs intact.
"""

    @staticmethod
    def build_comprehensive_cte_repair_prompt(
        sql: str, all_errors: List[ValidationError], schema_str: str, dialect: str
    ) -> str:
        """Build comprehensive prompt when multiple CTE error types exist

        Strategy:
        1. Categorize all errors
        2. Provide repair order guidance (circular first, then internal, then cleanup)
        3. Comprehensive instructions
        """
        categories = CTERepairStrategy.categorize_cte_errors(all_errors)

        error_summary = []
        repair_order = []

        if categories["circular"]:
            error_summary.append(f"- {len(categories['circular'])} CIRCULAR REFERENCE error(s)")
            repair_order.append("1. FIRST: Break circular dependencies")

        if categories["undefined"]:
            error_summary.append(f"- {len(categories['undefined'])} UNDEFINED CTE error(s)")
            repair_order.append("2. SECOND: Fix undefined CTE references")

        if categories["internal"]:
            error_summary.append(f"- {len(categories['internal'])} INTERNAL STRUCTURE error(s)")
            repair_order.append("3. THIRD: Fix internal CTE structure issues")

        if categories["unused"]:
            error_summary.append(f"- {len(categories['unused'])} UNUSED CTE warning(s)")
            repair_order.append("4. FINALLY: Clean up unused CTEs")

        detailed_errors = "\n\n".join(
            [
                f"### {category.upper()} ERRORS:\n" + "\n".join([f"  - {e.message}" for e in errs])
                for category, errs in categories.items()
                if errs
            ]
        )

        return f"""# Database Schema ({dialect}):
{schema_str}
```sql
{sql}
```
{chr(10).join(error_summary)}
{detailed_errors}
{chr(10).join(repair_order)}
1. Fix errors in the order shown above (circular first, unused last)
2. Breaking circular dependencies may automatically fix other issues
3. Preserve correct CTEs - only modify problematic ones
4. Ensure CTE dependency chain flows forward (no backwards references)
5. Each CTE should query either base tables OR previously defined CTEs
Fix ALL CTE-related errors following the repair order above.
Think step by step and fix each issue category in order.
Output ONLY the final corrected SQL.
"""

    @staticmethod
    def should_use_specialized_prompt(errors: List[ValidationError]) -> Tuple[bool, str]:
        """Determine if a specialized CTE prompt should be used

        Returns:
            (use_specialized, prompt_type)
            prompt_type: 'circular' | 'unused' | 'undefined' | 'internal' | 'comprehensive'
        """
        categories = CTERepairStrategy.categorize_cte_errors(errors)
        active_categories = [cat for cat, errs in categories.items() if errs and cat != "other"]

        if not active_categories:
            return False, None
        if len(active_categories) == 1:
            return True, active_categories[0]
        return True, "comprehensive"

    @staticmethod
    def get_repair_prompt(
        sql: str,
        errors: List[ValidationError],
        schema_str: str,
        dialect: str,
        missing_join_paths: Optional[List[str]] = None,
    ) -> Optional[str]:
        """Get the appropriate repair prompt for CTE errors

        Args:
            missing_join_paths: Suggested JOIN paths for disconnected tables

        Returns:
            Specialized prompt string or None if no CTE errors
        """
        errors = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
        if not errors:
            return None

        use_specialized, prompt_type = CTERepairStrategy.should_use_specialized_prompt(errors)

        if not use_specialized:
            return None

        categories = CTERepairStrategy.categorize_cte_errors(errors)

        if prompt_type == "circular":
            return CTERepairStrategy.build_repair_prompt_for_circular_reference(
                sql, categories["circular"][0], schema_str, dialect
            )
        elif prompt_type == "unused":
            return CTERepairStrategy.build_repair_prompt_for_unused_cte(
                sql, categories["unused"], schema_str, dialect
            )
        elif prompt_type == "internal":
            return CTERepairStrategy.build_repair_prompt_for_internal_cte_errors(
                sql,
                categories["internal"],
                schema_str,
                dialect,
                missing_join_paths=missing_join_paths,  # Pass JOIN paths
            )
        elif prompt_type == "comprehensive":
            return CTERepairStrategy.build_comprehensive_cte_repair_prompt(
                sql, errors, schema_str, dialect
            )

        return None
