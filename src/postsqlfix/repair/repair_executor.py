"""SQL执行器 - 支持多方言"""

import sqlite3
import time
from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Dict, List, Optional, Tuple


class SQLDialect(Enum):
    """支持的SQL方言"""

    MYSQL = "mysql"
    POSTGRESQL = "postgres"
    SQLITE = "sqlite"


class DialectExecutor(ABC):
    """SQL执行器抽象基类"""

    def __init__(self, connection_config: Dict):
        """
        Args:
            connection_config: 连接配置
                MySQL: {'host': ..., 'port': ..., 'user': ..., 'password': ..., 'database': ...}
                PostgreSQL: {'host': ..., 'port': ..., 'user': ..., 'password': ..., 'database': ...}
                SQLite: {'database': 'path/to/db.sqlite'}
        """
        self.connection_config = connection_config
        self.conn = None

    @abstractmethod
    def connect(self):
        """建立数据库连接"""

    @abstractmethod
    def execute(self, sql: str, timeout: int = 30) -> Tuple[Optional[List], Optional[str]]:
        """执行SQL

        Returns:
            (结果, 错误信息)
            成功: ([...], None)
            失败: (None, "error message")
        """

    @abstractmethod
    def close(self):
        """关闭连接"""

    @abstractmethod
    def get_dialect_functions(self) -> Dict[str, str]:
        """获取方言特定函数映射

        Returns:
            {标准函数名: 方言特定函数名}
        """

    @abstractmethod
    def get_type_cast_syntax(self) -> Dict[str, str]:
        """获取类型转换语法

        Returns:
            {标准类型: 方言特定语法}
        """

    def __enter__(self):
        self.connect()
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.close()


INCOMPLETE_WARNINGS = "Incomplete MySQL warning evidence for GROUP_CONCAT"
CONCAT_CUT = "MySQL warning 1260: GROUP_CONCAT result truncated"


def concat_warning(cursor, sql):
    """Inspect the drained result immediately, before another statement."""
    if "group_concat" not in sql.lower():
        return None
    count = getattr(cursor, "warning_count", None)
    if type(count) is not int or count < 0:
        return INCOMPLETE_WARNINGS
    # Even a zero count must agree with the available diagnostic rows.
    cursor.execute("SHOW WARNINGS")
    warnings = cursor.fetchall()
    if any(int(row[1]) == 1260 for row in warnings):
        return CONCAT_CUT
    return None if len(warnings) == count else INCOMPLETE_WARNINGS


class MySQLExecutor(DialectExecutor):
    """Read-only query execution, including queries starting with WITH."""

    def connect(self):
        if self.conn is not None and self.conn.is_connected():
            return
        import mysql.connector

        options = {
            k: self.connection_config[k]
            for k in ("host", "port", "user", "password", "database", "unix_socket")
            if k in self.connection_config
        }
        try:
            self.conn = mysql.connector.connect(**options, autocommit=True)
        except mysql.connector.Error as exc:
            raise ConnectionError(f"MySQL connection failed: {exc}") from exc

    def execute(self, sql: str, timeout: int = 30) -> Tuple[Optional[List], Optional[str]]:
        return self._execute_mysql(sql, timeout, False)

    def execute_candidate(self, sql, timeout=30):
        return self._execute_mysql(sql, timeout, True)

    def _execute_mysql(self, sql, timeout, candidate):
        if self.conn is None:
            return None, "Not connected to database"
        from postsqlfix.core.sql_parser import parse_mysql_query

        try:
            parse_mysql_query(sql)
            with self.conn.cursor() as cursor:
                cursor.execute("SET SESSION TRANSACTION READ ONLY")
                cursor.execute(
                    "SET SESSION max_execution_time = %s", (max(1, int(timeout * 1000)),)
                )
                cursor.execute(sql)
                rows = cursor.fetchall()
                if candidate and (problem := concat_warning(cursor, sql)):
                    return None, problem
                return (rows, None) if rows else (None, "No result returned")
        except Exception as exc:
            return None, f"Error executing SQL: {exc}"

    def close(self):
        if self.conn is not None:
            self.conn.close()
            self.conn = None

    def get_dialect_functions(self) -> Dict[str, str]:
        """MySQL函数映射"""
        return {
            "concat": "CONCAT",
            "substring": "SUBSTRING",
            "length": "LENGTH",
            "coalesce": "IFNULL",
            "current_date": "CURDATE()",
            "current_timestamp": "NOW()",
        }

    def get_type_cast_syntax(self) -> Dict[str, str]:
        """MySQL类型转换"""
        return {
            "integer": "CAST(? AS SIGNED)",
            "decimal": "CAST(? AS DECIMAL)",
            "varchar": "CAST(? AS CHAR)",
            "date": "CAST(? AS DATE)",
        }


@dataclass(frozen=True, eq=False)
class PostgreSQLFailure:
    connection: object
    statement: str
    code: str
    message: str


class PostgreSQLExecutor(DialectExecutor):
    """PostgreSQL执行器"""

    def connect(self):
        """连接PostgreSQL"""
        if self.conn is not None and not self.conn.closed:
            return
        try:
            import psycopg2

            self.conn = psycopg2.connect(
                host=self.connection_config.get("host", "localhost"),
                port=self.connection_config.get("port", 5432),
                user=self.connection_config["user"],
                password=self.connection_config["password"],
                database=self.connection_config["database"],
                connect_timeout=5,
            )

        except Exception as e:
            raise ConnectionError(f"PostgreSQL connection failed: {e}")

    def execute(self, sql: str, timeout: int = 30) -> Tuple[Optional[List], Optional[str]]:
        self.last_failure = None
        if self.conn is None or self.conn.closed:
            return None, "Not connected to database"
        try:
            # Each executor call is one transaction. A failed candidate cannot
            # leave the next attempt in an aborted transaction.
            with self.conn, self.conn.cursor() as cursor:
                cursor.execute("SET TRANSACTION READ ONLY")
                cursor.execute("SET LOCAL statement_timeout = %s", (max(1, int(timeout * 1000)),))
                cursor.execute(sql)
                if cursor.description is None:
                    return [("OK",)], None
                rows = cursor.fetchall()
                if not rows:
                    return None, "No result returned"
                return rows, None
        except Exception as exc:
            detail = str(exc)
            if getattr(exc, "pgcode", None) in {"42P01", "42703"}:
                detail = f"no such column or table: {detail}"
            message = f"Error executing SQL: {detail}"
            if getattr(exc, "pgcode", None):
                self.last_failure = PostgreSQLFailure(self.conn, sql, exc.pgcode, message)
            return None, message

    def close(self):
        """关闭PostgreSQL连接"""
        self.last_failure = None
        if self.conn:
            self.conn.close()
            self.conn = None

    def get_dialect_functions(self) -> Dict[str, str]:
        """PostgreSQL函数映射"""
        return {
            "concat": "||",  # 字符串拼接用 ||
            "substring": "SUBSTRING",
            "length": "LENGTH",
            "coalesce": "COALESCE",
            "current_date": "CURRENT_DATE",
            "current_timestamp": "CURRENT_TIMESTAMP",
        }

    def get_type_cast_syntax(self) -> Dict[str, str]:
        """PostgreSQL类型转换"""
        return {
            "integer": "?::integer",  # PostgreSQL特色语法
            "decimal": "?::numeric",
            "varchar": "?::varchar",
            "date": "?::date",
        }


class SQLiteExecutor(DialectExecutor):
    """SQLite执行器"""

    def connect(self):
        """连接SQLite"""
        if self.conn is not None:
            return
        try:
            db_path = self.connection_config["database"]
            # In-memory fixtures start empty. Files are read-only by default.
            readonly = self.connection_config.get("read_only", db_path != ":memory:")
            if readonly and db_path != ":memory:":
                db_path = Path(db_path).resolve().as_uri() + "?mode=ro"
            self.conn = sqlite3.connect(db_path, timeout=5, check_same_thread=False, uri=readonly)
            if readonly:
                self.conn.execute("PRAGMA query_only=ON")
                read_ops = {
                    sqlite3.SQLITE_SELECT,
                    sqlite3.SQLITE_READ,
                    sqlite3.SQLITE_FUNCTION,
                    sqlite3.SQLITE_RECURSIVE,
                }
                self.conn.set_authorizer(
                    lambda op, *args: sqlite3.SQLITE_OK if op in read_ops else sqlite3.SQLITE_DENY
                )

        except Exception as e:
            raise ConnectionError(f"SQLite connection failed: {e}")

    def execute(self, sql: str, timeout: int = 30) -> Tuple[Optional[List], Optional[str]]:
        """执行SQLite SQL"""
        self.connect()
        if not self.conn:
            return None, "Not connected to database"

        cursor = None
        deadline = time.monotonic() + timeout
        self.conn.set_progress_handler(lambda: int(time.monotonic() >= deadline), 2000)
        try:
            cursor = self.conn.cursor()

            cursor.execute(sql)

            if cursor.description is not None:
                if self.connection_config.get("first_result_only"):
                    # Drain the query so later engine errors are still visible.
                    first = None
                    while batch := cursor.fetchmany(512):
                        if first is None:
                            first = batch[0]
                    result = [first] if first is not None else []
                else:
                    result = cursor.fetchall()

                if not result:
                    return None, "No result returned"

                return result, None
            else:
                self.conn.commit()
                return [("OK",)], None

        except Exception as e:
            if (
                isinstance(e, sqlite3.OperationalError)
                and "interrupted" in str(e)
                and time.monotonic() >= deadline
            ):
                return None, "Error executing SQL: timeout"
            error_msg = f"Error executing SQL: {str(e)}"
            return None, error_msg

        finally:
            if cursor:
                cursor.close()
            self.conn.set_progress_handler(None, 0)

    def close(self):
        """关闭SQLite连接"""
        if self.conn:
            self.conn.close()
            self.conn = None

    def get_dialect_functions(self) -> Dict[str, str]:
        """SQLite函数映射"""
        return {
            "concat": "||",
            "substring": "SUBSTR",
            "length": "LENGTH",
            "coalesce": "IFNULL",
            "current_date": "date('now')",
            "current_timestamp": "datetime('now')",
        }

    def get_type_cast_syntax(self) -> Dict[str, str]:
        """SQLite类型转换"""
        return {
            "integer": "CAST(? AS INTEGER)",
            "decimal": "CAST(? AS REAL)",
            "varchar": "CAST(? AS TEXT)",
            "date": "CAST(? AS TEXT)",
        }


class DialectExecutorFactory:
    """执行器工厂"""

    _executors = {
        SQLDialect.MYSQL: MySQLExecutor,
        SQLDialect.POSTGRESQL: PostgreSQLExecutor,
        SQLDialect.SQLITE: SQLiteExecutor,
    }

    @classmethod
    def create(cls, dialect: str, connection_config: Dict) -> DialectExecutor:
        """创建执行器

        Args:
            dialect: 方言名称 ('mysql', 'postgres', 'sqlite')
            connection_config: 连接配置

        Returns:
            DialectExecutor实例
        """
        try:
            dialect_enum = SQLDialect(dialect.lower())
        except ValueError:
            raise ValueError(f"Unsupported dialect: {dialect}")

        executor_class = cls._executors.get(dialect_enum)
        if not executor_class:
            raise ValueError(f"No executor found for dialect: {dialect}")

        return executor_class(connection_config)

    @classmethod
    def register_dialect(cls, dialect: SQLDialect, executor_class: type):
        """注册新方言( 扩展点 )"""
        cls._executors[dialect] = executor_class
