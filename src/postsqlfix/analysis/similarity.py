import re
from typing import Optional, Set, Tuple


class SimilarityMatcher:
    WORD_MAPPINGS = {
        "lowest": "low",
        "highest": "high",
        "lowgrade": "lowgrade",
        "highgrade": "highgrade",
        "lowestgrade": "lowgrade",
        "highestgrade": "highgrade",
    }

    @classmethod
    def calculate(cls, str1: str, str2: str) -> float:
        if str1 is None or str2 is None:
            return 0.0
        str1, str2 = str(str1), str(str2)

        str1, str2 = str1.lower(), str2.lower()
        if str1 == str2:
            return 1.0
        str1_normalized = cls._normalize_string(str1)
        str2_normalized = cls._normalize_string(str2)

        if str1_normalized == str2_normalized:
            return 0.95
        for variant, standard in cls.WORD_MAPPINGS.items():
            if str1_normalized == variant and str2_normalized == standard:
                return 0.9
            if str2_normalized == variant and str1_normalized == standard:
                return 0.9
        if str1_normalized in str2_normalized or str2_normalized in str1_normalized:
            return 0.8
        tokens1 = cls._tokenize(str1_normalized)
        tokens2 = cls._tokenize(str2_normalized)

        if tokens1 and tokens2:
            intersection = len(tokens1 & tokens2)
            union = len(tokens1 | tokens2)
            jaccard_sim = intersection / union if union > 0 else 0
            if jaccard_sim > 0.7:
                return 0.85
        if abs(len(str1) - len(str2)) <= 2:
            common = sum(1 for a, b in zip(str1, str2) if a == b)
            max_len = max(len(str1), len(str2))
            if max_len > 0:
                similarity = common / max_len
                if similarity > 0.6:
                    return similarity
        if str1.strip() == str2.strip():
            return 0.9

        return 0.0

    @staticmethod
    def _normalize_string(s: str) -> str:
        return re.sub(r"[^a-z0-9]", "", s)

    @staticmethod
    def _tokenize(s: str) -> set:
        """分词"""
        tokens = re.findall(r"[a-z]+|\d+", s)
        return set(tokens)

    @classmethod
    def find_best_match(
        cls, target: str, candidates: Set[str], threshold: float = 0.7
    ) -> Optional[Tuple[str, float]]:
        best_match = None
        best_score = 0.0

        for candidate in candidates:
            score = cls.calculate(target, candidate)
            if score > best_score and score >= threshold:
                best_score = score
                best_match = candidate

        return (best_match, best_score) if best_match else None
