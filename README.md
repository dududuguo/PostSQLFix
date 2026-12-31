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

**Post-SQLFix** is a Python library for SQL repair with [model-checked safeguards](proofs/README.md#explicit-state-checks) against unauthorized edits and recurring errors. It aims to replace the **LLM + compiler errors** retry loop by identifying violated properties, proposing edits and checking each repair before applying it.

On **BIRD dev · SQLite**, the default validator detected **643 of 647 compiler failures** and flagged **0 of 2,417** queries that compiled. [Results by dataset and dialect](#error-detection)

## Installation

Install from source with Python 3.12 or later.

```sh
python -m pip install .
python -m postsqlfix demo
```

The demo runs offline using SQLite.

## Usage

Suppose `invoices.sqlite` has a column named `totalAmount`, but the query uses `total_amount`.

```python
from postsqlfix import repair_sqlite

result = repair_sqlite(
    "SELECT i.total_amount FROM invoices AS i WHERE id=1",
    "invoices.sqlite",
)

print(result.sql)
# SELECT i."totalAmount" FROM invoices AS i WHERE id=1
```

`repair_sqlite` opens the database read-only. If it cannot verify a repair, it returns the original SQL. Check `result.status` for `unchanged`, `repaired`, `unresolved` or `unavailable`.

Use `validate` to check SQL without running it, or `repair_query` with your own database connection. See the [SQLite example](examples/quickstart.py) and [MySQL guide](docs/mysql.md). PostgreSQL support is experimental.

For optional LLM proposals, install `python -m pip install ".[llm]"` and pass `model=...`. See [data handling](SECURITY.md).

## How it works

Post-SQLFix runs the original SQL first. If it executes, the query stays unchanged. Otherwise, the analyzer looks for violations at three levels.

| Layer | What it checks | Example |
| --- | --- | --- |
| $\alpha$ · Syntax | Can the SQL be parsed? | Missing closing parenthesis |
| $\beta$ · Structure | Are the clauses and aggregates well formed? | `MAX(COUNT(*))` in one query block |
| $\gamma$ · Context | Do names and types agree with the schema and scope? | `i.total_amount` does not exist |

The analyzer checks the canonical query $\Phi$ against schema $\Sigma$ and dialect $\Delta$. Each violation $v$ suggests repair operators $\mathcal M(v)$. The planner proposes a fix directly or asks an LLM to choose and combine edits.

```math
V = \mathrm{Analyze}(\Phi,\Sigma,\Delta), \qquad \Omega_{\mathrm{cand}} = \bigcup_{v \in V} \mathcal M(v)
```

### When is a repair accepted?

[`AC.Accept job spec offers sql`](proofs/Acceptance/AC.lean#L66) means that processing `offers` in order under `spec` produces `sql` as the first successful repair. Repair starts when the original SQL fails, falls within the supported fragment and has at least one tracked violation.

**1. Check one proposal** · [`AC.permitted`](proofs/Acceptance/AC.lean#L47)

The proposal must start from the current query. Every edit in the [plan](proofs/Acceptance/Composition.lean) must stay within its original permissions and preserve earlier guarantees.

In the invoice example, both queries run. Only the second keeps the original filter.

```diff
- SELECT i.totalAmount FROM invoices AS i
+ SELECT i.totalAmount FROM invoices AS i WHERE id=1
```

The monitor reanalyzes the whole candidate. The violation count must drop, and no resolved violation in $\mathcal H$ may recur.

```math
\lvert V_{\mathrm{cand}}\rvert < \lvert V\rvert \qquad \land \qquad V_{\mathrm{cand}} \cap \mathcal H = \varnothing
```

**2. Track progress across attempts** · [`AC.wins`](proofs/Acceptance/AC.lean#L55)

History starts empty. Each accepted step records the violations it resolves. The monitor tracks violation identities across scopes, so moving an unresolved reference into a CTE does not count as a fix.

```math
\mathcal H \gets \mathcal H \cup (V \setminus V_{\mathrm{cand}}), \qquad (\Phi,V) \gets (\Phi_{\mathrm{cand}},V_{\mathrm{cand}})
```

A plan costs one attempt. Rejection leaves the query and history unchanged. A new state resets the per-state budget (five attempts by default) while the overall count keeps increasing.

**3. Verify the final SQL** · [`AC.terminal`](proofs/Acceptance/AC.lean#L50)

The monitor returns a repair only when the SQL has changed, all tracked violations are gone, and the database confirms execution of that exact SQL for that attempt. If no repair passes, the API returns the original SQL.

| Dialect instance | Execution check |
| --- | --- |
| [`sqlite_accept`](proofs/Dialects/DialectAcceptance.lean#L83) | SQLite reaches `SQLITE_DONE` after zero or more rows. An error after the first row rejects the repair. |
| [`mysql_accept`](proofs/Dialects/DialectAcceptance.lean#L95) | The MySQL model parses one query and execution completes. For `GROUP_CONCAT`, the warning list must be complete and contain no truncation warning (1260). |

**[Exact acceptance in Lean](proofs/Acceptance/AbstractWork/Runtime.lean#L239)**

Under the [rule](proofs/Acceptance/Composition.lean) and [adapter](proofs/Acceptance/Kernel.lean) contracts, the Lean monitor returns `sql` if and only if the independent specification accepts it for that proposal sequence.

```lean
∀ offers sql, AC.monitor e.job (services e) offers = some sql ↔
              AC.Accept e.job (meaning e) offers sql
```

[Dialect proofs](proofs/README.md#dialect-acceptance) · [Bounded model checking](proofs/README.md#explicit-state-checks)

## Benchmark

**Datasets** · [BIRD](https://proceedings.neurips.cc/paper_files/paper/2023/hash/83fc8fab1710363050bbd1d4b8cc0021-Abstract-Datasets_and_Benchmarks.html) and [Mini-Dev](https://github.com/bird-bench/mini_dev) (Li et al., 2023) · [Spider](https://aclanthology.org/D18-1425/) (Yu et al., 2018) · [BEAVER](https://arxiv.org/abs/2409.02038) (Chen et al., 2024)

**SQL generators** · [Gen-SQL](https://aclanthology.org/2025.coling-main.256/) (Shi et al., 2025) · [TA-SQL](https://aclanthology.org/2024.findings-acl.324/) (Qu et al., 2024)

### BIRD dev · SQLite

Across both pipelines, Post-SQLFix left **72% fewer errors** than the LLM with compiler feedback alone (72 vs. 255).

| Method | Gen-SQL 7B errors left ↓ | EX ↑ | TA-SQL 7B errors left ↓ | EX ↑ |
| --- | ---: | ---: | ---: | ---: |
| Original SQL | 341 | 45.31% | 309 | 45.89% |
| LLM + compiler errors | 158 | 51.63% | 97 | 52.09% |
| **Post-SQLFix** | **46** | **53.59%** | **26** | **53.52%** |

Both methods used [Qwen2.5-Coder-7B-Instruct](https://huggingface.co/Qwen/Qwen2.5-Coder-7B-Instruct) on the same predictions. Our compiler feedback baseline follows the [self-debugging approach](https://arxiv.org/abs/2304.05128) of Chen et al. (2024). It supplies the question, schema, SQL and SQLite error for up to five attempts per query. Post-SQLFix allows five per repair state and one extra pass on failures.

Execution accuracy (EX) measures agreement with the reference across all 1,534 questions per pipeline. One Gen-SQL timeout counts as an EX miss and is excluded from the error counts.

### Multi-dialect benchmarks

On BIRD Mini-Dev, the share of executable queries rose from **82.67% to 98.20%** (1,473 of 1,500).

| Dataset | Dialect | Fixed / queued | Repair rate ↑ | Errors left ↓ | EX before → after |
| --- | --- | ---: | ---: | ---: | ---: |
| BIRD Mini-Dev | SQLite | 73 / 75 | **97.33%** | 2 | 43.60% → **51.00%** |
| BIRD Mini-Dev | MySQL | 58 / 68 | **85.29%** | 10 | 41.80% → **45.00%** |
| BIRD Mini-Dev | PostgreSQL | 102 / 117 | **87.18%** | 15 | 36.40% → **40.40%** |
| BEAVER · 7B | MySQL | 3,220 / 6,481 | **49.68%** | 3,261 | 1.59% → **2.53%** |
| BEAVER · 27B | MySQL | 2,101 / 2,818 | **74.56%** | 717 | 5.64% → **6.57%** |

A fix counts when the final query executes, even if it returns no rows. EX covers the full dataset.

- **BIRD Mini-Dev** covers 500 questions per dialect. SQLite includes 52 formatting fixes. MySQL includes 25 direct repairs and 33 fixes using new Qwen2.5-Coder-7B predictions.
- **BEAVER** uses 7,978 questions per generator (Qwen2.5-Coder-7B-Instruct and [Qwen3.8-27B-FP8](https://huggingface.co/Qwen/Qwen3.8-27B-FP8)). Qwen2.5-Coder-7B-Instruct ran one repair pass on both sets.

### Error detection

`validate()` checks the original SQL in standard mode without database feedback. **Recall** is the share of rejected queries it flags. **False positive rate** is the share of accepted queries it flags. Warnings do not count.

| Dataset | Dialect | Database check | Recall ↑ | False positive rate ↓ |
| --- | --- | --- | ---: | ---: |
| BIRD dev | SQLite | Compile | 643 / 647 (99.38%) | 0 / 2,417 (0.00%) |
| Spider dev | SQLite | Compile | 143 / 143 (100.00%) | 0 / 2,956 (0.00%) |
| BIRD Mini-Dev | SQLite | Compile | 17 / 18 (94.44%) | 0 / 425 (0.00%) |
| BIRD Mini-Dev | MySQL | Execute | 57 / 68 (83.82%) | 2 / 432 (0.46%) |
| BIRD Mini-Dev | MySQL + [catalog](docs/integration.md#mysql-catalog) | Execute | **64 / 68 (94.12%)** | **0 / 432 (0.00%)** |
| BIRD Mini-Dev | PostgreSQL | Execute | 113 / 117 (96.58%) | 0 / 383 (0.00%) |
| BEAVER | MySQL | Execute | 9,196 / 9,295 (98.93%) | 3 / 6,334 (0.05%) |

The two Mini-Dev MySQL rows use the same 500 predictions. The catalog adds the session SQL mode, indexes, generated columns and installed functions. All four remaining misses were scalar subqueries that returned multiple rows.

SQLite uses `EXPLAIN` on plain SQL, excluding 57 Markdown blocks on Mini-Dev. MySQL and PostgreSQL use read-only execution. BEAVER combines the original 7B and 27B predictions, counting empty results as successful executions.

**Standard mode** warns about possible division by zero in SQLite and PostgreSQL. PostgreSQL literal zero divisors always count as errors. Use [`mode="strict"`](docs/integration.md#reporting-modes) to treat data-dependent risks as errors too.

## Citation

Thanks to [Brenno Rodrigues](https://github.com/BRonen) for [sqlite-lean](https://github.com/BRonen/sqlite-lean), the SQLite bindings used in our [Lean execution tests](examples/CheckSQLite.lean).

If you use Post-SQLFix in your research, please cite the paper.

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
