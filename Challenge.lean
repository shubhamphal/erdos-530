module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Challenge Statement — Disproof of Erdős Problem #530 (Part ii) and Alon–Erdős (1985)

For `N : ℕ`, let `ell N` (`ℓ(N)`) denote the largest `k ≤ N` such that every `N`-element subset
`A ⊂ ℝ` contains a Sidon subset `S ⊆ A` of cardinality `k` (all pairwise sums distinct up to
commutativity). Riddell (1969) and Erdős (1973, p. 120; 1980, p. 109; Erdős Problem #530, Part ii)
asked whether `ℓ(N) ~ √N` as `N → ∞`, and Alon–Erdős (1985) asked whether every `N`-element subset
of `ℝ` can be covered by `(1 + o(1)) √N` Sidon subsets.

Both statements are false: for every `N ≥ 2 ^ 29400300`, there exists an `N`-element subset
`A ⊆ {1, …, 2N}` every Sidon subset of which has size strictly less than `(1 - 2 ^ (-1050004)) √N`.
-/

open Finset

/-- A set `A` in an additive commutative monoid is a Sidon set if `i₁ + j₁ = i₂ + j₂` with
`i₁, j₁, i₂, j₂ ∈ A` implies `{i₁, j₁} = {i₂, j₂}` (matching `FormalConjecturesForMathlib`). -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Erdos530

/-- `HasSidonSubsetOfCard A k` holds if `A` contains a Sidon subset of cardinality `k`. -/
def HasSidonSubsetOfCard (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ, S ⊆ A ∧ IsSidon (S : Set ℝ) ∧ S.card = k

/-- `UniformSidonSubsetSize N k` holds if every `N`-element `A : Finset ℝ` contains a Sidon subset
of cardinality `k`. -/
def UniformSidonSubsetSize (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonSubsetOfCard A k

/-- `ell N` (`ℓ(N)`) is the largest `k ≤ N` such that every `N`-element `A : Finset ℝ` contains a
Sidon subset of cardinality `k`. -/
noncomputable def ell (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (UniformSidonSubsetSize N) N

/-- `HasSidonCoverOfCardAtMost A k` holds if `A` is the union of at most `k` Sidon subsets. -/
def HasSidonCoverOfCardAtMost (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ C : Finset (Finset ℝ),
    C.card ≤ k ∧ (∀ S ∈ C, S ⊆ A ∧ IsSidon (S : Set ℝ)) ∧ C.biUnion id = A

/-- `UniformSidonCoverBound N k` holds if every `N`-element `A : Finset ℝ` can be covered by at
most `k` Sidon subsets. -/
def UniformSidonCoverBound (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonCoverOfCardAtMost A k

/-- Quantitative construction: for every `N ≥ 2 ^ 29400300`, there exists `A ⊆ {1, …, 2N}` of size
`N` whose Sidon subsets all have size strictly less than `(1 - 2 ^ (-1050004)) √N`. -/
theorem exists_finset_Icc_max_sidon_lt (N : ℕ) (hN : 2 ^ 29400300 ≤ N) :
    ∃ A ⊆ Icc 1 (2 * N), A.card = N ∧
      ∀ S ⊆ A, IsSidon (S : Set ℕ) →
        (S.card : ℝ) < (1 - (2 : ℝ) ^ (-1050004 : ℤ)) * Real.sqrt N := by
  sorry

/-- Quantitative upper bound `ℓ(N) < (1 - 2 ^ (-1050004)) √N` for every `N ≥ 2 ^ 29400300`. -/
theorem ell_lt (N : ℕ) (hN : 2 ^ 29400300 ≤ N) :
    (ell N : ℝ) < (1 - (2 : ℝ) ^ (-1050004 : ℤ)) * Real.sqrt N := by
  sorry

open scoped Asymptotics in
/-- Disproof of Erdős Problem #530 (Part ii): `ℓ(N)` is not asymptotically equivalent to `√N`. -/
theorem erdos_530.parts.ii.false :
    ¬ ((fun N : ℕ => (ell N : ℝ)) ~[Filter.atTop] (fun N : ℕ => Real.sqrt N)) := by
  sorry

/-- Disproof of the Alon–Erdős (1985) Sidon covering question: one cannot cover every `N`-element
subset of `ℝ` by `(1 + o(1)) √N` Sidon subsets. -/
theorem erdos_530.variants.alon_erdos.false :
    ¬ (∃ K : ℕ → ℕ,
        (∀ N, UniformSidonCoverBound N (K N)) ∧
        ∀ ε > 0, ∀ᶠ N in Filter.atTop, (K N : ℝ) ≤ (1 + ε) * (N : ℝ).sqrt) := by
  sorry

end Erdos530

end
