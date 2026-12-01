# Erdős Problem #530 (Part ii) & Alon–Erdős (1985) — Lean 4 Disproof

Unconditional, formally verified Lean 4 disproof of **Erdős Problem #530 (Part ii)**
(Riddell 1969; Erdős 1973, p. 120; 1980, p. 109; [erdosproblems.com/530](https://www.erdosproblems.com/530))
and the **Alon–Erdős (1985)** Sidon covering question, together with a standalone
LaTeX exposition.

## Main Results

Let $\ell(N)$ denote the largest integer $k$ such that every $N$-element subset
$A \subset \mathbb{R}$ contains a Sidon subset $S \subseteq A$ of size $k$. We prove:

1. **`Erdos530.exists_finset_Icc_max_sidon_lt`**: For every $N \ge 2^{29400300}$, there exists
   $A \subseteq \{1, \dots, 2N\}$ with $|A| = N$ every Sidon subset of which has size strictly
   less than $(1 - 2^{-1050004})\sqrt{N}$.
2. **`Erdos530.ell_lt`**: For every $N \ge 2^{29400300}$,
   $\ell(N) < (1 - 2^{-1050004})\sqrt{N}$.
3. **`Erdos530.erdos_530.parts.ii.false`**: $\ell(N) \not\sim \sqrt{N}$ as $N \to \infty$.
4. **`Erdos530.erdos_530.variants.alon_erdos.false`**: One cannot cover every $N$-element
   subset of $\mathbb{R}$ by $(1 + o(1))\sqrt{N}$ Sidon subsets.

All four theorems depend strictly on the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom axioms, `0` `native_decide`).

## Repository Layout

- `Challenge.lean` — small human-auditable statement module (Mathlib imports only).
- `Solution.lean` — connects `Challenge.lean` to the proved declarations in `Erdos530.lean`.
- `Erdos530.lean` — complete self-contained Lean 4 proof (3,779 lines).
- `paper/erdos_530.tex`, `paper/erdos_530.pdf` — standalone 25-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification.
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification & Palomar Submission

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
