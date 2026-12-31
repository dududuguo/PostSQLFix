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

Post-SQLFix runs the original SQL first. If it executes, the query stays unchanged. On a SQL error, the analyzer checks three layers. A parse failure stops analysis before the other two layers.

| Layer | What it checks | Example |
| --- | --- | --- |
| $\alpha$ · Syntax | Can the SQL be parsed? | Missing closing parenthesis |
| $\beta$ · Structure | Are the clauses and aggregates well formed? | `MAX(COUNT(*))` in one query block |
| $\gamma$ · Context | Do names and types agree with the schema and scope? | `i.total_amount` does not exist |

**Analyze and propose.** The analyzer checks the canonical query $\Phi$ against schema $\Sigma$ and dialect $\Delta$. Each violation $v$ suggests edits $\mathcal{M}(v)$. The planner can propose a fix directly or ask an LLM to choose.

```math
\begin{aligned}
V                     &\gets \mathrm{Analyze}(\Phi,\Sigma,\Delta) \\
\Omega_{\mathrm{cand}} &\gets \bigcup_{v \in V} \mathcal{M}(v) \\
\Phi_{\mathrm{cand}}   &\gets \mathrm{Propose}(\Phi,V,\Omega_{\mathrm{cand}},\mathcal{H})
\end{aligned}
```

**Verify before applying.** The monitor reanalyzes the candidate to obtain $V_{\mathrm{cand}}$. All three checks must pass. The history $\mathcal H$ starts empty.

```math
\begin{aligned}
\text{Progress}      &\quad \lvert V_{\mathrm{cand}}\rvert < \lvert V\rvert \\
\text{No regression} &\quad V_{\mathrm{cand}} \cap \mathcal H = \varnothing \\
\text{Allowed edits} &\quad \exists\,\Lambda \subseteq \Omega_{\mathrm{cand}} : \mathrm{InvariantOK}(\Phi,\Phi_{\mathrm{cand}},\Lambda)
\end{aligned}
```

**Update the state.** Record the resolved violations before moving to the new query.

```math
\mathcal H \gets \mathcal H \cup (V \setminus V_{\mathrm{cand}}), \qquad (\Phi,V) \gets (\Phi_{\mathrm{cand}},V_{\mathrm{cand}})
```

A rejected proposal costs one attempt and leaves the query and history unchanged. The default budget is $k_{\max}=5$ proposals per state.

In the invoice example, both proposals run. The [monitor](docs/architecture.md) rejects the first because fixing a column name doesn't authorize removing the filter.

```diff
- SELECT i.totalAmount FROM invoices AS i
+ SELECT i.totalAmount FROM invoices AS i WHERE id=1
```

The API returns a repair only after all tracked violations are gone and the database confirms execution. Otherwise it returns the original SQL. [Database-only errors](docs/architecture.md#3-check-a-proposed-step) require a supported diagnostic.

**[Theorem](proofs/Acceptance/AbstractWork/Runtime.lean).** If the rule checks and adapters satisfy their [contracts](proofs/Acceptance/Kernel.lean), the Lean monitor and the [acceptance specification](proofs/Acceptance/AC.lean) agree on which query to return, if any, for every ordered sequence of proposals.

```lean
∀ xs sql, monitor e.job (services e) xs = some sql ↔ Accept e.job (meaning e) xs sql
```

We also use [bounded model checking](proofs/README.md#explicit-state-checks) to test edit permissions, retries and execution receipts across multiple repair steps.

## Benchmark

**Datasets** · [BIRD](https://proceedings.neurips.cc/paper_files/paper/2023/hash/83fc8fab1710363050bbd1d4b8cc0021-Abstract-Datasets_and_Benchmarks.html) and [Mini-Dev](https://github.com/bird-bench/mini_dev) (Li et al., 2023) · [Spider](https://aclanthology.org/D18-1425/) (Yu et al., 2018) · [BEAVER](https://arxiv.org/abs/2409.02038) (Chen et al., 2024)

### BIRD dev · SQLite

Across both pipelines, Post-SQLFix left **72% fewer errors** than the LLM with compiler feedback alone (72 vs. 255).

| Method | Gen-SQL 7B errors left ↓ | EX ↑ | TA-SQL 7B errors left ↓ | EX ↑ |
| --- | ---: | ---: | ---: | ---: |
| Original SQL | 341 | 45.31% | 309 | 45.89% |
| LLM + compiler errors | 158 | 51.63% | 97 | 52.09% |
| **Post-SQLFix** | **46** | **53.59%** | **26** | **53.52%** |

Both methods used the same predictions and Qwen2.5-Coder-7B-Instruct. The baseline allowed five attempts per query. Post-SQLFix allowed five attempts per repair state and retried unresolved queries in a second pass.

Execution accuracy (EX) measures agreement with the reference across all 1,534 questions per pipeline. One Gen-SQL timeout counts as an EX miss and is excluded from the error counts.

### Multi-dialect benchmarks

Across three BIRD Mini-Dev dialects, **1,473 of 1,500** final queries executed successfully (**98.20%**, up from 82.67%).

| Dataset | Dialect | Fixed / queued | Repair rate ↑ | Errors left ↓ | EX before → after |
| --- | --- | ---: | ---: | ---: | ---: |
| BIRD Mini-Dev | SQLite | 73 / 75 | **97.33%** | 2 | 43.60% → **51.00%** |
| BIRD Mini-Dev | MySQL | 58 / 68 | **85.29%** | 10 | 42.60% → **45.80%** |
| BIRD Mini-Dev | PostgreSQL | 102 / 117 | **87.18%** | 15 | 36.80% → **40.80%** |
| BEAVER · 7B | MySQL | 3,220 / 6,481 | **49.68%** | 3,261 | 1.59% → **2.53%** |
| BEAVER · 27B | MySQL | 2,101 / 2,818 | **74.56%** | 717 | 5.64% → **6.57%** |

A fix counts when the final query executes, even if it returns no rows. EX covers the full dataset.

- **BIRD Mini-Dev** covers 500 questions per dialect. The MySQL total includes 25 fixes to the original SQL and 33 after Qwen2.5-Coder-7B generated new SQL.
- **BEAVER** uses 7,978 questions per generator (Qwen2.5-Coder-7B-Instruct and Qwen3.8-27B-FP8). Qwen2.5-Coder-7B-Instruct ran one repair pass on both sets.

### Error detection

We run `validate()` in standard mode on the **original SQL before repair**, using the schema and dialect without database feedback. **Recall** measures how many queries the validator flags among those the database rejects. **False positive rate** measures how often it flags queries the database accepts. Warnings do not count.

| Dataset | Dialect | Database check | Recall ↑ | False positive rate ↓ |
| --- | --- | --- | ---: | ---: |
| BIRD dev | SQLite | Compile | 643 / 647 (99.38%) | 0 / 2,417 (0.00%) |
| Spider dev | SQLite | Compile | 143 / 143 (100.00%) | 0 / 2,956 (0.00%) |
| BIRD Mini-Dev | SQLite | Compile | 17 / 18 (94.44%) | 0 / 425 (0.00%) |
| BIRD Mini-Dev | MySQL | Execute | 51 / 68 (75.00%) | 3 / 432 (0.69%) |
| BIRD Mini-Dev | PostgreSQL | Execute | 113 / 117 (96.58%) | 0 / 383 (0.00%) |
| BEAVER | MySQL | Execute | 9,196 / 9,295 (98.93%) | 6 / 6,334 (0.09%) |

SQLite uses `EXPLAIN` on plain SQL, excluding 57 Markdown blocks on Mini-Dev. MySQL and PostgreSQL use read-only execution. BEAVER combines the original 7B and 27B predictions, counting empty results as successful executions.

**Standard mode** warns about possible division by zero in SQLite and PostgreSQL. PostgreSQL literal zero divisors always count as errors. Use [`mode="strict"`](docs/integration.md#reporting-modes) to treat data-dependent risks as errors too.

## Citation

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
