module

public import Mathlib.Data.Finset.Card

@[expose] public section


namespace ShannonC7C9aLB

def adjC7 (a b : Fin 7) : Prop :=
  a = b ∨ (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val

def StrongAdj {n : ℕ} (u v : Fin n → Fin 7) : Prop :=
  u ≠ v ∧ ∀ i : Fin n, adjC7 (u i) (v i)

def IsIndepSet (n : ℕ) (S : Finset (Fin n → Fin 7)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ StrongAdj u v

def TargetStatement : Prop :=
  ∃ S : Finset (Fin 700 → Fin 7),
    IsIndepSet 700 S ∧
    (32588407947990178053791872645941782299736 : ℕ) ^ 700 <
      S.card * (10 : ℕ) ^ (40 * 700)

end ShannonC7C9aLB
