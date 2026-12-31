"""诊断系统基类"""

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, List


class DiagnosticSeverity(Enum):
    """诊断严重性级别"""

    ERROR = "error"  # 必须修复
    WARNING = "warning"  # 建议修复
    INFO = "info"  # 提示信息


@dataclass
class DiagnosticResult:
    """诊断结果"""

    severity: DiagnosticSeverity
    category: str  # 'dialect', 'syntax', 'semantic'
    issue_type: str  # 'FUNCTION_INCOMPATIBLE', 'TYPE_MISMATCH'
    message: str
    location: str = None  # SQL中的位置
    suggestion: str = None  # 修复建议

    def to_dict(self) -> Dict[str, Any]:
        """转换为字典"""
        return {
            "severity": self.severity.value,
            "category": self.category,
            "type": self.issue_type,
            "message": self.message,
            "location": self.location,
            "suggestion": self.suggestion,
        }


class BaseDiagnostic(ABC):
    """诊断器抽象基类"""

    @abstractmethod
    def check(self, sql: str, **kwargs) -> List[DiagnosticResult]:
        """执行诊断检查

        Args:
            sql: 待检查的SQL语句
            **kwargs: 额外参数

        Returns:
            诊断结果列表
        """

    @property
    @abstractmethod
    def category(self) -> str:
        """诊断类别"""
