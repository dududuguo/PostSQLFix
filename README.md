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

**Post-SQLFix** is a Python library that repairs LLM-generated SQL and leaves executable queries unchanged. Its [model-checked repair loop](proofs/README.md#explicit-state-checks) rejects unauthorized edits and prevents resolved errors from recurring.

On [BIRD dev · SQLite](#benchmark), Post-SQLFix left **72% fewer errors** than an LLM with compiler feedback alone (72 vs. 255). The [validator](#error-detection) caught **643 of 647** compiler errors with **zero false positives**.

## Installation

From the repository root, install the library and run the offline SQLite demo.

```sh
python -m pip install .
python -m postsqlfix demo
```

## Usage

The [SQLite example](examples/quickstart.py) creates `invoices.sqlite` with a column named `totalAmount`. The query uses `total_amount` by mistake.

```python
from postsqlfix import repair_sqlite

result = repair_sqlite(
    "SELECT i.total_amount FROM invoices AS i WHERE id=1",
    "invoices.sqlite",
)
print(result.sql)
```

```diff
- SELECT i.total_amount FROM invoices AS i WHERE id=1
+ SELECT i."totalAmount" FROM invoices AS i WHERE id=1
```

To check SQL without executing it, load the schema once and reuse it.

```python
from postsqlfix import FormalSchema, validate

schema = FormalSchema.from_connection(connection, dialect="mysql")
report = validate(sql, schema)
```

[MySQL](docs/mysql.md) · [PostgreSQL (experimental)](docs/integration.md#live-schemas) · [Offline schemas](docs/integration.md#offline-schemas) · [Custom executors](docs/integration.md#provide-an-executor)

## How it works

| Layer | What it checks | Example |
| --- | --- | --- |
| $\alpha$ · Syntax | Can the SQL be parsed? | Missing closing parenthesis |
| $\beta$ · Structure | Are the clauses and aggregates well formed? | `MAX(COUNT(*))` in one query block |
| $\gamma$ · Context | Do names and types agree with the schema and scope? | `i.total_amount` does not exist |

The analyzer checks the query $\Phi$ against schema $\Sigma$ and dialect $\Delta$. Each violation $v$ suggests repair operators $\mathcal M(v)$.

```math
V = \mathrm{Analyze}(\Phi,\Sigma,\Delta), \qquad \Omega_{\mathrm{cand}} = \bigcup_{v \in V} \mathcal M(v)
```

The planner proposes a fix directly or asks an [LLM](docs/integration.md#model-proposals) to choose and combine edits. Each step must reduce the violation count and stay within its edit permissions. In the invoice example, the monitor rejects any fix that changes `WHERE id=1`.

If the retry budget runs out, Post-SQLFix returns the original SQL. The default is five attempts per state.

[Lean theorem · `PostSQLFix.guarantees`](proofs/README.md#top-level-theorem) · [Data handling](SECURITY.md)

## Benchmark

### BIRD dev · SQLite

| Method | Gen-SQL 7B errors left ↓ | EX ↑ | TA-SQL 7B errors left ↓ | EX ↑ |
| --- | ---: | ---: | ---: | ---: |
| Original SQL | 341 | 45.31% | 309 | 45.89% |
| LLM + compiler errors | 158 | 51.63% | 97 | 52.09% |
| **Post-SQLFix** | **46** | **53.59%** | **26** | **53.52%** |

Both methods use [Qwen2.5-Coder-7B-Instruct](https://huggingface.co/Qwen/Qwen2.5-Coder-7B-Instruct) on the same predictions. The [compiler feedback baseline](https://arxiv.org/abs/2304.05128) gets five attempts per query. Post-SQLFix gets five per state and a second pass on failures.

**Execution accuracy (EX)** is the share of queries whose results match the reference. Each pipeline covers 1,534 questions. One Gen-SQL timeout counts as an EX miss and is excluded from error counts.

### Repair across dialects

| Dataset | Dialect | Fixed / queued | Repair rate ↑ | Errors left ↓ | EX before → after |
| --- | --- | ---: | ---: | ---: | ---: |
| BIRD Mini-Dev | SQLite | 73 / 75 | **97.33%** | 2 | 43.60% → **51.00%** |
| BIRD Mini-Dev | MySQL | 58 / 68 | **85.29%** | 10 | 41.80% → **45.00%** |
| BIRD Mini-Dev | PostgreSQL | 115 / 117 | **98.29%** | 2 | 36.80% → **41.80%** |
| BEAVER · 7B | MySQL | 3,220 / 6,481 | **49.68%** | 3,261 | 1.59% → **2.53%** |
| BEAVER · 27B | MySQL | 2,101 / 2,818 | **74.56%** | 717 | 5.64% → **6.57%** |

A fix counts when the SQL executes, including empty results. EX covers all questions.

- **Mini-Dev** · 500 questions per dialect. SQLite includes 52 formatting fixes. MySQL includes 25 direct repairs and 33 fixes on regenerated predictions. We evaluated PostgreSQL 18.7 on December 31, 2026 (UTC) with parallel aggregation disabled.
- **BEAVER** · 7,978 questions per generator. Qwen2.5-Coder-7B repaired both the 7B and [27B](https://huggingface.co/Qwen/Qwen3.8-27B-FP8) predictions in one pass.

### Error detection

We run `validate()` in [standard mode](docs/integration.md#reporting-modes) and count only errors. **Recall** measures how often it flags SQL the database rejects. **False positive rate** measures how often it flags SQL the database accepts.

| Dataset | Dialect | Database check | Recall ↑ | False positive rate ↓ |
| --- | --- | --- | ---: | ---: |
| BIRD dev | SQLite | Compile | 643 / 647 (99.38%) | 0 / 2,417 (0.00%) |
| Spider dev | SQLite | Compile | 143 / 143 (100.00%) | 0 / 2,956 (0.00%) |
| BIRD Mini-Dev | SQLite | Compile | 17 / 18 (94.44%) | 0 / 425 (0.00%) |
| BIRD Mini-Dev | MySQL | Execute | 64 / 68 (94.12%) | 0 / 432 (0.00%) |
| BIRD Mini-Dev | PostgreSQL | Execute | 113 / 117 (96.58%) | 0 / 383 (0.00%) |
| BEAVER | MySQL | Execute | 9,196 / 9,295 (98.93%) | 3 / 6,334 (0.05%) |

SQLite uses `EXPLAIN` on plain SQL, excluding 57 Markdown blocks on Mini-Dev. MySQL and PostgreSQL use read-only execution. Mini-Dev uses live schemas with full MySQL function visibility. BEAVER combines both generators.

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
