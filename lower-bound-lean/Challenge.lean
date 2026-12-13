module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
Canonical definitions for a finite-dimensional independent-set witness in the
700-fold strong graph product `C_7^{\boxtimes 700}` certifying
`|S|^{1/700} > 3.2588407947990178053791872645941782299736`
(which directly implies `C_9a = Θ(C_7) > 3.2588407947990178053791872645941782299736`).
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

/-- Target theorem: existence of an independent set `S ⊆ (Fin 700 → Fin 7)` in
`C_7^{\boxtimes 700}` certifying `|S|^{1/700} > 3.2588407947990178053791872645941782299736`. -/
def TargetStatement : Prop :=
  ∃ S : Finset (Fin 700 → Fin 7),
    IsIndepSet 700 S ∧
    (32588407947990178053791872645941782299736 : ℕ) ^ 700 <
      S.card * (10 : ℕ) ^ (40 * 700)

end ShannonC7C9aLB

/-- Target theorem for the `C_9a` Shannon capacity lower bound. -/
theorem solution : ShannonC7C9aLB.TargetStatement := by
  sorry
