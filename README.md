<p align="center">
  <img src="docs/assets/postsqlfix.svg" width="88" height="88" alt="">
</p>
<h1 align="center">Post-SQLFix</h1>
<p align="center"><strong>Property-guided repair for LLM-generated SQL</strong></p>

<p align="center">
  <a href="https://arxiv.org/abs/2610.41472"><img alt="arXiv 2610.41472" src="https://img.shields.io/badge/arXiv-2610.41472-b31b1b?logo=arxiv&amp;logoColor=white"></a>
  <a href="#installation"><img alt="Python 3.12+" src="https://img.shields.io/badge/Python-3.12%2B-3776ab?logo=python&amp;logoColor=white"></a>
  <a href="proofs/README.md"><img alt="Lean 4.29.1" src="https://img.shields.io/badge/Lean-4.29.1-574ac7"></a>
  <a href="LICENSE"><img alt="MIT License" src="https://img.shields.io/badge/License-MIT-16a34a"></a>
</p>

<p align="center">
  <a href="#usage">Usage</a> ·
  <a href="#how-it-works">How it works</a> ·
  <a href="docs/integration.md">API</a> ·
  <a href="#benchmark">Benchmark</a> ·
  <a href="proofs/README.md">Proofs</a> ·
  <a href="#citation">Citation</a>
</p>

**Post-SQLFix** checks and repairs LLM-generated SQL for SQLite, MySQL, and PostgreSQL. It runs the original query first and leaves it unchanged if it executes, even when the result is empty.

The [model-checked repair loop](proofs/README.md#explicit-state-checks) rejects edits outside the repair plan and blocks previously resolved violations from returning. [Model calls](docs/integration.md#model-proposals) are optional.

## Installation

Run the offline demo from the repository root.

```sh
python -m pip install .
python -m postsqlfix demo
```

## Usage

### Repair a query

Given a SQLite database with `invoices.totalAmount`, Post-SQLFix can correct the column name without a model.

```python
from postsqlfix import repair_sqlite

result = repair_sqlite(
    "SELECT i.total_amount FROM invoices AS i WHERE id=1",
    "invoices.sqlite",
)
if result.executable:
    print(result.sql)
else:
    print(result.status)
```

```diff
- SELECT i.total_amount FROM invoices AS i WHERE id=1
+ SELECT i."totalAmount" FROM invoices AS i WHERE id=1
```

[Run the example](examples/quickstart.py) · [CLI](docs/integration.md#sqlite-and-the-command-line) · [Repair results](docs/integration.md#repair-results)

### Check SQL without running it

Load the schema once from a live connection and reuse it across queries.

```python
from postsqlfix import FormalSchema, validate

schema = FormalSchema.from_connection(connection, dialect="mysql")
report = validate(sql, schema)
for error in report.errors:
    print(error.error_type, error.message)
```

[MySQL](docs/mysql.md) · [PostgreSQL (experimental)](docs/integration.md#live-schemas) · [Offline schemas](docs/integration.md#offline-schemas) · [Custom executors](docs/integration.md#provide-an-executor)

## How it works

| Layer | What it checks | Example |
| --- | --- | --- |
| $\alpha$ · Syntax | Can the SQL be parsed? | Missing closing parenthesis |
| $\beta$ · Structure | Are the clauses and aggregates well formed? | `MAX(COUNT(*))` in one query block |
| $\gamma$ · Context | Do names and types agree with the schema and scope? | `i.total_amount` does not exist |

The analyzer uses the schema $\Sigma$ and dialect $\Delta$ to find violations in the query $\Phi$. Each violation contributes candidate edits.

```math
V = \mathrm{Analyze}(\Phi,\Sigma,\Delta), \qquad \Omega_{\mathrm{cand}} = \bigcup_{v \in V} \mathcal M(v)
```

The planner can propose a known fix or ask a model to choose among alternatives. The monitor rechecks each proposal. A fix for `total_amount` can change the column name, but it must preserve `WHERE id=1`.

When the analyzer finds violations, each accepted step must reduce their count. The default budget is five attempts per state. If no repair passes validation and execution, you get the original SQL back.

[Repair loop](docs/architecture.md) · [Lean guarantees](proofs/README.md#top-level-theorem) · [Data handling](SECURITY.md)

## Benchmark

### BIRD dev · SQLite

| Method | Gen-SQL 7B<br>Errors left · EX | TA-SQL 7B<br>Errors left · EX | Repair rate ↑ | Tokens ↓ | Time ↓ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original SQL | 341 · 45.31% | 309 · 45.89% | — | — | — |
| [LLM + compiler errors](https://proceedings.iclr.cc/paper_files/paper/2024/hash/2460396f2d0d421885997dd1612ac56b-Abstract-Conference.html) (ICLR 2024) | 158 · 51.63% | 97 · 52.09% | 60.77% | — | — |
| [MapleRepair](https://github.com/JaviS-Rei/NL2SQL_Error_Empirical) (FSE 2026) | 60 · 54.43% | 40 · 53.98% | 84.62% | 10,012 | 7.77 s |
| **Post-SQLFix** | **40 · 55.15%** | **23 · 55.15%** | **90.31%** | **1,884** | **2.37 s** |

**Repair rate** counts initial failures that now execute, including empty results. **EX** measures execution accuracy across all questions. Tokens and time are averages per initial failure with [Qwen2.5-Coder-7B-Instruct](https://huggingface.co/Qwen/Qwen2.5-Coder-7B-Instruct). SQLite EX includes empty-result alignment for Post-SQLFix.

### Repair across dialects

| Dataset | Dialect | Method | Fixed / queued ↑ | Errors left ↓ | EX before → after | Tokens ↓ | Time ↓ |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| BIRD Mini-Dev | SQLite | [MapleRepair](https://github.com/JaviS-Rei/NL2SQL_Error_Empirical) | 71 / 75 (94.67%) | 4 | 43.40% → 51.80% | 4,197 | 2.86 s |
| BIRD Mini-Dev | SQLite | **Post-SQLFix** | **74 / 75 (98.67%)** | **1** | 43.40% → **52.00%** | **334** | **0.44 s** |
| BIRD Mini-Dev | MySQL | Post-SQLFix | 61 / 68 (89.71%) | 7 | 41.80% → **45.40%** | 3,393 | 4.58 s |
| BIRD Mini-Dev | PostgreSQL | Post-SQLFix | 115 / 117 (98.29%) | 2 | 36.60% → **41.40%** | 613 | 1.52 s |
| BEAVER · 7B | MySQL | Post-SQLFix | 3,220 / 6,481 (49.68%) | 3,261 | 1.59% → **2.53%** | — | — |
| BEAVER · 27B | MySQL | Post-SQLFix | 2,101 / 2,818 (74.56%) | 717 | 5.64% → **6.57%** | — | — |

**Mini-Dev** uses 500 questions per dialect. Time and tokens include retries on one H200. SQLite includes 52 formatting fixes. MySQL includes 27 direct fixes and 34 after regeneration.

**BEAVER** uses 7,978 questions per generator. The same 7B model repairs both sets of predictions.

### Error detection

**Recall** is the share of queries that fail on the database and are flagged by the checker. **False positive rate** is the share of executable queries flagged as errors. Warnings do not count.

| Dataset | Dialect | Method | Recall ↑ | False positive rate ↓ |
| --- | --- | --- | ---: | ---: |
| BIRD dev | SQLite | [MapleRepair](https://github.com/JaviS-Rei/NL2SQL_Error_Empirical) | 644 / 647 (99.54%) | 356 / 2,417 (14.73%) |
| BIRD dev | SQLite | **Post-SQLFix** | **645 / 647 (99.69%)** | **0 / 2,417 (0.00%)** |
| Spider dev | SQLite | Post-SQLFix | 143 / 143 (100.00%) | 0 / 2,956 (0.00%) |
| BIRD Mini-Dev | SQLite | Post-SQLFix | 17 / 18 (94.44%) | 0 / 425 (0.00%) |
| BIRD Mini-Dev | MySQL | Post-SQLFix | 64 / 68 (94.12%) | 0 / 432 (0.00%) |
| BIRD Mini-Dev | PostgreSQL | Post-SQLFix | 113 / 117 (96.58%) | 0 / 383 (0.00%) |
| BEAVER | MySQL | Post-SQLFix | 9,196 / 9,295 (98.93%) | 3 / 6,334 (0.05%) |

**Datasets** · [BIRD](https://proceedings.neurips.cc/paper_files/paper/2023/hash/83fc8fab1710363050bbd1d4b8cc0021-Abstract-Datasets_and_Benchmarks.html) and [Mini-Dev](https://github.com/bird-bench/mini_dev) (Li et al., 2023) · [Spider](https://aclanthology.org/D18-1425/) (Yu et al., 2018) · [BEAVER](https://arxiv.org/abs/2409.02038) (Chen et al., 2024)

**SQL generators** · [Gen-SQL](https://aclanthology.org/2025.coling-main.256/) (Shi et al., 2025) · [TA-SQL](https://aclanthology.org/2024.findings-acl.324/) (Qu et al., 2024)

## Citation

```bibtex
@misc{guo2026postsqlfixpropertyguidedrepairllmgenerated,
      title={Post-SQLFix: Property-Guided Repair of LLM-Generated SQL with Runtime Verification},
      author={Zhihao Guo and Zonghan Wu and Yilei Shao and Haizhou Du and
              Nan Tang and Xiao Cheng and Huan Huo},
      year={2026},
      eprint={2610.41472},
      archivePrefix={arXiv},
      primaryClass={cs.SE},
      url={https://arxiv.org/abs/2610.41472},
}
```

Thanks to [Brenno Rodrigues](https://github.com/BRonen) for [sqlite-lean](https://github.com/BRonen/sqlite-lean), the SQLite bindings used in our [Lean execution tests](examples/CheckSQLite.lean).
