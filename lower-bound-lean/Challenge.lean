module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
Definitions for a 700-dimensional independent-set witness in the 700th strong
graph power `C_7^{\boxtimes 700}` certifying
`|S|^{1/700} > 3.2588407947990178053791872645941782299736`
(which implies the corresponding lower bound for `C_9 = Θ(C_7)`,
`teorth/optimizationproblems` entry `9a`).
-/

namespace ShannonC7C9aLB

/-- Reflexive adjacency in the 7-cycle `C_7`: two vertices are equal or at distance `1` mod `7`. -/
def adjC7 (a b : Fin 7) : Prop :=
  a = b ∨ (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val

/-- Adjacency in the `n`-fold strong graph product `C_7^{\boxtimes n}`. -/
def StrongAdj {n : ℕ} (u v : Fin n → Fin 7) : Prop :=
  u ≠ v ∧ ∀ i : Fin n, adjC7 (u i) (v i)

/-- Independent set in the `n`-fold strong graph product `C_7^{\boxtimes n}`. -/
def IsIndepSet (n : ℕ) (S : Finset (Fin n → Fin 7)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ StrongAdj u v

/-- Existence of an independent set in `C_7^{\boxtimes 700}` exceeding the stated rate. -/
def TargetStatement : Prop :=
  ∃ S : Finset (Fin 700 → Fin 7),
    IsIndepSet 700 S ∧
    (32588407947990178053791872645941782299736 : ℕ) ^ 700 <
      S.card * (10 : ℕ) ^ (40 * 700)

end ShannonC7C9aLB

/-- Comparator challenge placeholder. The proof is provided in `Solution.lean`. -/
theorem solution : ShannonC7C9aLB.TargetStatement := by
  sorry
