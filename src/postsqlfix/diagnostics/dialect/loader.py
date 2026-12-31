"""配置加载器 - 从YAML/JSON加载方言配置"""

import json
import re
from copy import copy
from pathlib import Path
from typing import Any, Dict, Optional, Set

import yaml


class DialectConfig:
    """方言配置数据类"""

    def __init__(self, config_dict: Dict[str, Any]):
        self.dialect_name: str = config_dict["dialect_name"]
        self.sqlglot_dialect: str = config_dict["sqlglot_dialect"]
        self.division_risk_policy = config_dict.get("division_risk_policy", "error")
        self.identifier_quote: str = config_dict.get("identifier_quote", '"')
        self.incompatible_functions: Dict[str, Dict] = config_dict.get("incompatible_functions", {})
        self.compatible_functions: Dict[str, Dict] = config_dict.get("compatible_functions", {})
        self.native_call_spacing = frozenset(config_dict.get("native_call_spacing", ()))
        self.native_call_arity = dict(config_dict.get("native_call_arity", {}))
        self.native_rules = dict(config_dict.get("native_rules", {}))
        if self.sqlglot_dialect == "mysql":
            conflict = self.compatible_functions.keys() & self.incompatible_functions.keys()
            if conflict:
                raise ValueError(f"Conflicting MySQL function definitions: {sorted(conflict)}")
        self.reserved_keywords: Set[str] = set(
            kw.upper() for kw in config_dict.get("reserved_keywords", [])
        )
        self.type_casts: Dict[str, Dict] = config_dict.get("type_casts", {})
        self.operand_casts = config_dict.get("operand_casts", {})
        self._build_type_registry()
        self.function_validation_rules: list = config_dict.get("function_validation_rules", [])
        self.structural_rules = dict(config_dict.get("structural_rules", {}))
        self._set_sql_mode(config_dict.get("sql_mode"))
        self.function_rewrites = {}
        for name, spec in config_dict.get("function_rewrites", {}).items():
            if not isinstance(name, str) or not re.fullmatch(r"[a-zA-Z_]\w*", name):
                raise ValueError(f"Invalid function name: {name}")
            if not isinstance(spec, dict) or not (
                spec == {"operator": "max_minus_min"}
                or (
                    set(spec) == {"rename"}
                    and isinstance(spec["rename"], str)
                    and re.fullmatch(r"[a-zA-Z_]\w*", spec["rename"])
                )
            ):
                raise ValueError(f"Unsupported rewrite for {name}")
            self.function_rewrites[name.upper()] = spec

    def _set_sql_mode(self, mode: str | None):
        self.sql_mode = None
        if mode is None:
            return
        if self.sqlglot_dialect != "mysql" or not isinstance(mode, str):
            raise ValueError("sql_mode must be a MySQL mode string")
        self.sql_mode = frozenset(x.strip().upper() for x in mode.split(",") if x.strip())
        self.structural_rules["only_full_group_by"] = "ONLY_FULL_GROUP_BY" in self.sql_mode

    def with_sql_mode(self, mode: str):
        """Bind one session without mutating the shared profile."""
        config = copy(self)
        config.structural_rules = self.structural_rules.copy()
        config._set_sql_mode(mode)
        return config

    def _build_type_registry(self):
        """构建类型注册表( 包含别名 )"""
        self.type_registry: Set[str] = set()

        for type_name, type_info in self.type_casts.items():
            self.type_registry.add(type_name.upper())
            for alias in type_info.get("aliases", []):
                self.type_registry.add(alias.upper())

    def get_incompatible_function_info(self, func_name: str) -> Optional[Dict]:
        """获取不兼容函数信息"""
        return self.incompatible_functions.get(func_name.upper())

    def is_reserved_keyword(self, identifier: str) -> bool:
        """检查是否为保留字"""
        return identifier.upper() in self.reserved_keywords

    def is_valid_type(self, type_name: str) -> bool:
        """检查类型是否有效"""
        return type_name.upper() in self.type_registry

    def get_all_function_validation_rules(self) -> list:
        """获取所有扁平化函数验证规则"""
        return self.function_validation_rules

    def get_enabled_function_validation_rules(self) -> list:
        """获取启用的扁平化函数验证规则"""
        return [rule for rule in self.function_validation_rules if rule.get("enabled", True)]

    def normalize_identifier_quotes(self, sql: str) -> str:
        """
        Normalize identifier quotes to this dialect's syntax.

        Converts SQL Server bracket syntax [] and other dialect quotes
        to the appropriate quote syntax for this dialect based on identifier_quote.

        Args:
            sql: SQL query string

        Returns:
            SQL string with normalized identifier quotes

        Example:
            >>> config.normalize_identifier_quotes("SELECT [My Column] FROM table")
            'SELECT "My Column" FROM table'  # for SQLite/PostgreSQL
            'SELECT `My Column` FROM table'  # for MySQL
        """
        if not sql:
            return sql

        target_quote = self.identifier_quote
        if self.sqlglot_dialect == "mysql":
            if "[" not in sql or "]" not in sql:
                return sql
            # Only paired bracket tokens can delimit an identifier. JSON
            # paths, regex literals, quoted names and comments are opaque.
            from sqlglot import tokenize
            from sqlglot.errors import TokenError
            from sqlglot.tokens import TokenType

            try:
                tokens = tokenize(sql, read="mysql")
            except TokenError:
                return sql
            left = None
            edits = []
            for token in tokens:
                if token.token_type == TokenType.L_BRACKET:
                    if left is not None:
                        return sql
                    left = token.start
                elif token.token_type == TokenType.R_BRACKET:
                    if left is None:
                        return sql
                    name = sql[left + 1 : token.start]
                    if re.fullmatch(r"[\w$][\w$ ]*", name) and (
                        not left or sql[left - 1].isspace() or sql[left - 1] in ".,("
                    ):
                        edits.append((left, token.end + 1, target_quote + name + target_quote))
                    left = None
            if left is not None:
                return sql
            for start, end, replacement in reversed(edits):
                sql = sql[:start] + replacement + sql[end:]
            return sql
        if self.sqlglot_dialect == "sqlite":
            if "[" not in sql and "`" not in sql:
                return sql
            from sqlglot import tokenize
            from sqlglot.errors import TokenError
            from sqlglot.tokens import TokenType

            try:
                tokens = tokenize(sql, read="sqlite")
            except TokenError:
                return sql
            pieces = []
            start = 0
            for token in tokens:
                if token.token_type == TokenType.IDENTIFIER and sql[token.start] in "[`":
                    pieces.extend(
                        (sql[start : token.start], '"' + token.text.replace('"', '""') + '"')
                    )
                    start = token.end + 1
            return "".join(pieces) + sql[start:]
        bracket_pattern = r"\[([^\]]+)\]"

        def replace_bracket(match):
            identifier = match.group(1)
            return f"{target_quote}{identifier}{target_quote}"

        normalized_sql = re.sub(bracket_pattern, replace_bracket, sql)
        if target_quote == '"':
            normalized_sql = self._convert_backticks_to_quotes(normalized_sql, '"')
        elif target_quote == "`":
            pass  # For now, only handle bracket -> backtick

        return normalized_sql

    def _convert_backticks_to_quotes(self, sql: str, target_quote: str) -> str:
        """
        Convert backtick-quoted identifiers to target quote.
        Only converts backticks that appear to be identifier quotes, not those in strings.
        """
        backtick_pattern = r"`([^`]+)`"

        def replace_backtick(match):
            identifier = match.group(1)
            return f"{target_quote}{identifier}{target_quote}"

        return re.sub(backtick_pattern, replace_backtick, sql)


class DialectConfigLoader:
    """方言配置加载器"""

    def __init__(self, config_dir: Optional[Path] = None):
        """
        Args:
            config_dir: 配置文件目录, 默认为 diagnostics/dialect/configs/
        """
        self.bundled = config_dir is None
        if config_dir is None:
            config_dir = Path(__file__).parent / "configs"

        self.config_dir = Path(config_dir)
        self.rule_dir = self.config_dir / "rules"
        self._cache = {}

    def load(self, dialect: str, *, profile=None) -> DialectConfig:
        """加载方言配置

        Args:
            dialect: 方言名称 ('mysql', 'postgres', 'sqlite')

        Returns:
            DialectConfig实例

        Raises:
            FileNotFoundError: 配置文件不存在
            ValueError: 配置格式错误
        """
        key = (dialect.lower(), profile)
        if key in self._cache:
            return self._cache[key]
        config_path = self._find_config_file(
            "postgresql" if self.bundled and dialect.lower() == "postgres" else dialect
        )
        config_dict = self._load_config_file(config_path)
        config_dict = self._merge_learned_rules(dialect, config_dict)
        if profile is not None:
            if not re.fullmatch(r"[a-zA-Z0-9_-]+", profile):
                raise ValueError("Invalid profile name")
            extra = self._load_config_file(self.config_dir / "profiles" / (profile + ".yaml"))
            if extra.get("dialect") != dialect.lower():
                raise ValueError(f"Profile {profile} is incompatible with {dialect}")
            unknown = set(extra) - {"dialect", "function_rewrites", "structural_rules"}
            if unknown:
                raise ValueError(f"Unsupported profile options: {sorted(unknown)}")
            overrides = extra.get("structural_rules", {})
            if not isinstance(overrides, dict) or any(
                key not in config_dict.get("structural_rules", {}) or type(value) is not bool
                for key, value in overrides.items()
            ):
                raise ValueError("Expected boolean overrides for declared structural rules")
            if overrides:
                config_dict["structural_rules"].update(overrides)
            config_dict.setdefault("function_rewrites", {}).update(
                extra.get("function_rewrites", {})
            )
        config = DialectConfig(config_dict)
        self._cache[key] = config

        return config

    def _find_config_file(self, dialect: str) -> Path:
        """查找配置文件

        支持的文件格式: .yaml, .yml, .json
        """
        dialect_lower = dialect.lower()
        if not re.fullmatch(r"[a-z0-9_-]+", dialect_lower):
            raise ValueError("Invalid dialect name")
        for ext in [".yaml", ".yml", ".json"]:
            config_path = self.config_dir / f"{dialect_lower}{ext}"
            if config_path.exists():
                return config_path
        available = [f.stem for f in self.config_dir.glob("*.[yj][sa][mo][ln]")]
        raise FileNotFoundError(
            f"Configuration file for dialect '{dialect}' not found in {self.config_dir}. "
            f"Available dialects: {', '.join(available)}"
        )

    def _load_config_file(self, config_path: Path) -> Dict[str, Any]:
        """加载配置文件"""
        try:
            with open(config_path, "r", encoding="utf-8") as f:
                if config_path.suffix in [".yaml", ".yml"]:
                    return yaml.safe_load(f)
                elif config_path.suffix == ".json":
                    return json.load(f)
                else:
                    raise ValueError(f"Unsupported config format: {config_path.suffix}")

        except Exception as e:
            raise ValueError(f"Failed to load config from {config_path}: {e}")

    def _merge_learned_rules(self, dialect: str, base_config: Dict[str, Any]) -> Dict[str, Any]:
        """合并学习的规则到基础配置"""
        learned_rules_dir = self.rule_dir / dialect.lower()
        if dialect.lower() == "mysql":
            # Historical examples include placeholder identifiers and contradictory
            # rules. Neither directory order nor generated SQL grants edit authority.
            approved = base_config.get("approved_learned_files", [])
            if not isinstance(approved, list):
                raise ValueError("Expected a list of approved MySQL rule files")
            incompatible = base_config.setdefault("incompatible_functions", {})
            curated = set(incompatible) | set(base_config.get("compatible_functions", {}))
            for filename in approved:
                if not isinstance(filename, str) or not re.fullmatch(r"[\w-]+\.yaml", filename):
                    raise ValueError("Invalid MySQL learned rule filename")
                source = learned_rules_dir / filename
                if source.is_symlink() or not source.is_file():
                    raise ValueError(f"Missing or unsafe MySQL learned rule file: {filename}")
                data = self._load_config_file(source)
                entries = data.get("incompatible_functions", {})
                if not isinstance(entries, dict):
                    raise ValueError(f"Expected MySQL functions in {filename}")
                for key, info in entries.items():
                    if not isinstance(key, str) or not re.fullmatch(r"[A-Za-z_]\w*", key):
                        raise ValueError(f"Invalid function name in {filename}")
                    name = key.upper()
                    if name in curated:
                        continue
                    if name in incompatible or not isinstance(info, dict):
                        raise ValueError(f"Ambiguous learned function {name}")
                    incompatible[name] = {
                        k: info[k]
                        for k in ("alternative", "description", "example")
                        if isinstance(info.get(k), str)
                    }
                    incompatible[name]["severity"] = "warning"
            return base_config
        if dialect.lower() == "postgres" and not learned_rules_dir.exists():
            learned_rules_dir = learned_rules_dir.with_name("postgresql")

        if not learned_rules_dir.exists():
            return base_config

        for rule_file in sorted(learned_rules_dir.glob("*.yaml")):
            try:
                with open(rule_file, "r", encoding="utf-8") as f:
                    learned_config = yaml.safe_load(f)

                if not learned_config:
                    continue

                if "incompatible_functions" in learned_config:
                    if "incompatible_functions" not in base_config:
                        base_config["incompatible_functions"] = {}
                    base_config["incompatible_functions"].update(
                        learned_config["incompatible_functions"]
                    )

                if "incompatible_operators" in learned_config:
                    if "incompatible_operators" not in base_config:
                        base_config["incompatible_operators"] = {}
                    base_config["incompatible_operators"].update(
                        learned_config["incompatible_operators"]
                    )

                if "reserved_keywords" in learned_config:
                    if "reserved_keywords" not in base_config:
                        base_config["reserved_keywords"] = []
                    existing = set(base_config["reserved_keywords"])
                    for kw in learned_config["reserved_keywords"]:
                        if kw not in existing:
                            base_config["reserved_keywords"].append(kw)

                if "structural_rules" in learned_config:
                    if "structural_rules" not in base_config:
                        base_config["structural_rules"] = {}
                    base_config["structural_rules"].update(learned_config["structural_rules"])

            except Exception:
                continue

        return base_config

    def list_available_dialects(self) -> list:
        """列出可用的方言"""
        dialects = set()

        for pattern in ["*.yaml", "*.yml", "*.json"]:
            for config_file in self.config_dir.glob(pattern):
                dialects.add(config_file.stem)

        return sorted(dialects)

    def reload(self, dialect: str, *, profile=None) -> DialectConfig:
        """重新加载配置( 清除缓存 )"""
        for key in list(self._cache):
            if key[0] == dialect.lower():
                del self._cache[key]
        return self.load(dialect, profile=profile)


_default_loader = DialectConfigLoader()


def load_dialect_config(dialect: str, *, profile=None) -> DialectConfig:
    """便捷函数: 加载方言配置"""
    return _default_loader.load(dialect, profile=profile)


def list_dialects() -> list:
    """便捷函数: 列出可用方言"""
    return _default_loader.list_available_dialects()


def native_rules(schema, dialect):
    config = getattr(schema, "dialect_config", None)
    if getattr(config, "sqlglot_dialect", None) != dialect:
        config = load_dialect_config(dialect)
    return config.native_rules or load_dialect_config(dialect).native_rules


def reader(dialect, schema):
    if dialect in ("postgres", "mysql"):
        from .native_parser import native_reader

        return native_reader(dialect)
    if dialect == "sqlite":
        from .sqlite_parser import sqlite_reader

        return sqlite_reader(schema)
    return dialect
