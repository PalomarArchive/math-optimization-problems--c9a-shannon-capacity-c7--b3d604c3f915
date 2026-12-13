module

public import C9a.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.FinCases

@[expose] public section


namespace ShannonC7C9aLB

open scoped Classical

abbrev V5 := Fin 5 → Fin 7

def adjC7b (a b : Fin 7) : Bool :=
  a == b || (a.val + 1) % 7 == b.val || (b.val + 1) % 7 == a.val

lemma adjC7b_eq_true_iff (a b : Fin 7) : adjC7b a b = true ↔ adjC7 a b := by
  simp [adjC7b, adjC7, or_assoc]

lemma adjC7_refl (a : Fin 7) : adjC7 a a := Or.inl rfl

lemma adjC7_symm {a b : Fin 7} (h : adjC7 a b) : adjC7 b a := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

def adj5 (u v : V5) : Prop := ∀ i : Fin 5, adjC7 (u i) (v i)

def adj5b (u v : V5) : Bool :=
  adjC7b (u 0) (v 0) && adjC7b (u 1) (v 1) && adjC7b (u 2) (v 2) &&
  adjC7b (u 3) (v 3) && adjC7b (u 4) (v 4)

lemma adj5b_eq_true_iff (u v : V5) : adj5b u v = true ↔ adj5 u v := by
  constructor
  · intro h i
    simp only [adj5b, Bool.and_eq_true, adjC7b_eq_true_iff] at h
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · intro h
    simp only [adj5b, Bool.and_eq_true, adjC7b_eq_true_iff]
    exact ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩

lemma adj5_refl (u : V5) : adj5 u u := fun i => adjC7_refl (u i)

lemma adj5_symm {u v : V5} (h : adj5 u v) : adj5 v u := fun i => adjC7_symm (h i)

def AdjK {k : ℕ} (u v : Fin k → V5) : Prop := ∀ i : Fin k, adj5 (u i) (v i)

lemma AdjK_refl {k : ℕ} (u : Fin k → V5) : AdjK u u := fun i => adj5_refl (u i)

lemma AdjK_symm {k : ℕ} {u v : Fin k → V5} (h : AdjK u v) : AdjK v u := fun i => adj5_symm (h i)

def IsIndep5 (k : ℕ) (S : Finset (Fin k → V5)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ AdjK u v

def Sep5 (k : ℕ) (A B : Finset (Fin k → V5)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, ¬ AdjK u v

lemma Sep5.symm {k : ℕ} {A B : Finset (Fin k → V5)} (h : Sep5 k A B) : Sep5 k B A :=
  fun v hv u hu hadj => h u hu v hv (AdjK_symm hadj)

lemma Sep5.mono {k : ℕ} {A A' B B' : Finset (Fin k → V5)}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : Sep5 k A B) : Sep5 k A' B' :=
  fun u hu v hv => h u (hA hu) v (hB hv)

lemma Sep5.disjoint {k : ℕ} {A B : Finset (Fin k → V5)} (h : Sep5 k A B) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro u huA huB
  exact h u huA u huB (AdjK_refl u)

lemma Sep5.empty_left {k : ℕ} (B : Finset (Fin k → V5)) : Sep5 k ∅ B := by
  intro u hu; simp at hu

lemma Sep5.empty_right {k : ℕ} (A : Finset (Fin k → V5)) : Sep5 k A ∅ := by
  intro _ _ v hv; simp at hv

lemma Sep5.union_left {k : ℕ} {A1 A2 B : Finset (Fin k → V5)}
    (h1 : Sep5 k A1 B) (h2 : Sep5 k A2 B) : Sep5 k (A1 ∪ A2) B := by
  intro u hu v hv
  rcases Finset.mem_union.mp hu with h | h
  · exact h1 u h v hv
  · exact h2 u h v hv

lemma Sep5.union_right {k : ℕ} {A B1 B2 : Finset (Fin k → V5)}
    (h1 : Sep5 k A B1) (h2 : Sep5 k A B2) : Sep5 k A (B1 ∪ B2) :=
  (h1.symm.union_left h2.symm).symm

lemma Sep5.biUnion_left {ι : Type*} {k : ℕ} {I : Finset ι} {f : ι → Finset (Fin k → V5)}
    {B : Finset (Fin k → V5)} (h : ∀ i ∈ I, Sep5 k (f i) B) : Sep5 k (I.biUnion f) B := by
  intro u hu v hv
  rcases Finset.mem_biUnion.mp hu with ⟨i, hi, hui⟩
  exact h i hi u hui v hv

lemma Sep5.biUnion_right {ι : Type*} {k : ℕ} {I : Finset ι} {f : ι → Finset (Fin k → V5)}
    {A : Finset (Fin k → V5)} (h : ∀ i ∈ I, Sep5 k A (f i)) : Sep5 k A (I.biUnion f) :=
  (Sep5.biUnion_left fun i hi => (h i hi).symm).symm

lemma IsIndep5.empty (k : ℕ) : IsIndep5 k ∅ := by
  intro u hu; simp at hu

lemma IsIndep5.subset {k : ℕ} {A B : Finset (Fin k → V5)} (hAB : A ⊆ B) (hB : IsIndep5 k B) :
    IsIndep5 k A :=
  fun u hu v hv hne => hB u (hAB hu) v (hAB hv) hne

lemma IsIndep5.sep_sdiff {k : ℕ} {C A : Finset (Fin k → V5)}
    (hC : IsIndep5 k C) (hAC : A ⊆ C) : Sep5 k A (C \ A) := by
  intro u hu v hv
  have hvC := (Finset.mem_sdiff.mp hv).1
  have hvA := (Finset.mem_sdiff.mp hv).2
  exact hC u (hAC hu) v hvC (fun heq => hvA (heq ▸ hu))

lemma IsIndep5.union {k : ℕ} {A B : Finset (Fin k → V5)}
    (hA : IsIndep5 k A) (hB : IsIndep5 k B) (hsep : Sep5 k A B) : IsIndep5 k (A ∪ B) := by
  intro u hu v hv hne
  rcases Finset.mem_union.mp hu with huA | huB <;> rcases Finset.mem_union.mp hv with hvA | hvB
  · exact hA u huA v hvA hne
  · exact hsep u huA v hvB
  · exact hsep.symm u huB v hvA
  · exact hB u huB v hvB hne

lemma card_union_of_sep5 {k : ℕ} {A B : Finset (Fin k → V5)} (hsep : Sep5 k A B) :
    (A ∪ B).card = A.card + B.card :=
  Finset.card_union_of_disjoint hsep.disjoint

lemma IsIndep5.biUnion {ι : Type*} {k : ℕ} {I : Finset ι} {f : ι → Finset (Fin k → V5)}
    (hind : ∀ i ∈ I, IsIndep5 k (f i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Sep5 k (f i) (f j)) :
    IsIndep5 k (I.biUnion f) := by
  intro u hu v hv hne
  rcases Finset.mem_biUnion.mp hu with ⟨i, hi, hui⟩
  rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
  by_cases hij : i = j
  · subst hij; exact hind i hi u hui v hvj hne
  · exact hsep i hi j hj hij u hui v hvj

lemma card_biUnion_of_sep5 {ι : Type*} {k : ℕ} {I : Finset ι} {f : ι → Finset (Fin k → V5)}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Sep5 k (f i) (f j)) :
    (I.biUnion f).card = ∑ i ∈ I, (f i).card :=
  Finset.card_biUnion fun i hi j hj hij => (hsep i hi j hj hij).disjoint

def concat5 (m n : ℕ) : (Fin m → V5) × (Fin n → V5) ≃ (Fin (m + n) → V5) where
  toFun p := Fin.addCases p.1 p.2
  invFun f := (fun i => f (Fin.castAdd n i), fun j => f (Fin.natAdd m j))
  left_inv p := by
    ext i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv f := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]

lemma adjK_concat5_iff {m n : ℕ} (p q : (Fin m → V5) × (Fin n → V5)) :
    AdjK (concat5 m n p) (concat5 m n q) ↔ AdjK p.1 q.1 ∧ AdjK p.2 q.2 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := h (Fin.castAdd n i)
      simpa [concat5, Fin.addCases_left] using this
    · have := h (Fin.natAdd m j)
      simpa [concat5, Fin.addCases_right] using this
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa [concat5, Fin.addCases_left] using h1 a
    · simpa [concat5, Fin.addCases_right] using h2 b

noncomputable def prodSet5 {m n : ℕ}
    (A : Finset (Fin m → V5)) (B : Finset (Fin n → V5)) : Finset (Fin (m + n) → V5) :=
  (A ×ˢ B).map (concat5 m n).toEmbedding

lemma mem_prodSet5 {m n : ℕ} {A : Finset (Fin m → V5)} {B : Finset (Fin n → V5)}
    {x : Fin (m + n) → V5} :
    x ∈ prodSet5 A B ↔ ∃ a ∈ A, ∃ b ∈ B, concat5 m n (a, b) = x := by
  simp only [prodSet5, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩

lemma prodSet5_card {m n : ℕ} (A : Finset (Fin m → V5)) (B : Finset (Fin n → V5)) :
    (prodSet5 A B).card = A.card * B.card := by
  rw [prodSet5, Finset.card_map, Finset.card_product]

lemma prodSet5_indep {m n : ℕ} {A : Finset (Fin m → V5)} {B : Finset (Fin n → V5)}
    (hA : IsIndep5 m A) (hB : IsIndep5 n B) : IsIndep5 (m + n) (prodSet5 A B) := by
  intro u hu v hv hne hadj
  rcases mem_prodSet5.mp hu with ⟨a1, ha1, b1, hb1, rfl⟩
  rcases mem_prodSet5.mp hv with ⟨a2, ha2, b2, hb2, rfl⟩
  rw [adjK_concat5_iff] at hadj
  by_cases ha : a1 = a2
  · subst ha
    have hb : b1 ≠ b2 := fun h => hne (by subst h; rfl)
    exact hB b1 hb1 b2 hb2 hb hadj.2
  · exact hA a1 ha1 a2 ha2 ha hadj.1

lemma prodSet5_sep_left {m n : ℕ} {A1 A2 : Finset (Fin m → V5)} {B1 B2 : Finset (Fin n → V5)}
    (hA : Sep5 m A1 A2) : Sep5 (m + n) (prodSet5 A1 B1) (prodSet5 A2 B2) := by
  intro u hu v hv hadj
  rcases mem_prodSet5.mp hu with ⟨a1, ha1, b1, _, rfl⟩
  rcases mem_prodSet5.mp hv with ⟨a2, ha2, b2, _, rfl⟩
  rw [adjK_concat5_iff] at hadj
  exact hA a1 ha1 a2 ha2 hadj.1

lemma prodSet5_sep_right {m n : ℕ} {A1 A2 : Finset (Fin m → V5)} {B1 B2 : Finset (Fin n → V5)}
    (hB : Sep5 n B1 B2) : Sep5 (m + n) (prodSet5 A1 B1) (prodSet5 A2 B2) := by
  intro u hu v hv hadj
  rcases mem_prodSet5.mp hu with ⟨a1, _, b1, hb1, rfl⟩
  rcases mem_prodSet5.mp hv with ⟨a2, _, b2, hb2, rfl⟩
  rw [adjK_concat5_iff] at hadj
  exact hB b1 hb1 b2 hb2 hadj.2

def blockEquiv700 : (Fin 140 → V5) ≃ (Fin 700 → Fin 7) where
  toFun f i := f ⟨i.val / 5, by omega⟩ ⟨i.val % 5, by omega⟩
  invFun g b c := g ⟨5 * b.val + c.val, by omega⟩
  left_inv f := by
    ext b c
    have h1 : (5 * b.val + c.val) / 5 = b.val := by omega
    have h2 : (5 * b.val + c.val) % 5 = c.val := by omega
    simp only [h1, h2, Fin.eta]
  right_inv g := by
    ext i
    have h : 5 * (i.val / 5) + i.val % 5 = i.val := by omega
    simp only [h, Fin.eta]

lemma exists_indep700_of_indep5 (S : Finset (Fin 140 → V5)) (hS : IsIndep5 140 S) :
    ∃ S' : Finset (Fin 700 → Fin 7), IsIndepSet 700 S' ∧ S'.card = S.card := by
  refine ⟨S.map blockEquiv700.toEmbedding, ?_, Finset.card_map _⟩
  intro u hu v hv hadj
  rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
  have hne : x ≠ y := fun h => hadj.1 (by subst h; rfl)
  refine hS x hx y hy hne fun b c => ?_
  have := hadj.2 ⟨5 * b.val + c.val, by omega⟩
  have h1 : (5 * b.val + c.val) / 5 = b.val := by omega
  have h2 : (5 * b.val + c.val) % 5 = c.val := by omega
  simpa [blockEquiv700, h1, h2] using this


def reqSep (a b : Fin 7) : Bool :=
  match a.val, b.val with
  | 0, 4 | 4, 0 => true
  | 0, 5 | 5, 0 => true
  | 0, 6 | 6, 0 => true
  | 1, 2 | 2, 1 => true
  | 1, 3 | 3, 1 => true
  | 1, 4 | 4, 1 => true
  | 1, 5 | 5, 1 => true
  | 1, 6 | 6, 1 => true
  | 2, 3 | 3, 2 => true
  | 2, 5 | 5, 2 => true
  | 3, 6 | 6, 3 => true
  | _, _ => false

def flipColor (a : Fin 7) : Fin 7 :=
  match a with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 6
  | ⟨6, _⟩ => 5

lemma reqSep_flip (a b : Fin 7) : reqSep (flipColor a) (flipColor b) = reqSep a b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma flipColor_invol (a : Fin 7) : flipColor (flipColor a) = a := by
  fin_cases a <;> rfl

structure ColoredSys (k : ℕ) where
  reg : Fin 7 → Finset (Fin k → V5)
  indep : ∀ c : Fin 7, IsIndep5 k (reg c)
  sep : ∀ a b : Fin 7, reqSep a b = true → Sep5 k (reg a) (reg b)

def SameFrame {k : ℕ} (L S : ColoredSys k) : Prop :=
  L.reg 0 = S.reg 0 ∧ L.reg 4 = S.reg 4 ∧ L.reg 5 = S.reg 5 ∧ L.reg 6 = S.reg 6

lemma SameFrame.refl {k : ℕ} (L : ColoredSys k) : SameFrame L L := ⟨rfl, rfl, rfl, rfl⟩

lemma SameFrame.symm {k : ℕ} {L S : ColoredSys k} (h : SameFrame L S) : SameFrame S L :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

lemma SameFrame.trans {k : ℕ} {A B C : ColoredSys k}
    (h1 : SameFrame A B) (h2 : SameFrame B C) : SameFrame A C :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

def flipSys {k : ℕ} (L : ColoredSys k) : ColoredSys k where
  reg c := L.reg (flipColor c)
  indep c := L.indep (flipColor c)
  sep a b hab := L.sep (flipColor a) (flipColor b) (by rw [reqSep_flip]; exact hab)

lemma flipSys_sameFrame {k : ℕ} {L S : ColoredSys k} (h : SameFrame L S) :
    SameFrame (flipSys L) (flipSys S) :=
  ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

lemma flipSys_sep_cross {k : ℕ} {L1 L2 : ColoredSys k} {a b : Fin 7}
    (h : Sep5 k (L1.reg (flipColor a)) (L2.reg (flipColor b))) :
    Sep5 k ((flipSys L1).reg a) ((flipSys L2).reg b) := h


private lemma sep_pairs_B {m n : ℕ} (L : ColoredSys m) (R : ColoredSys n) :
    let P0 := prodSet5 (L.reg 0) (R.reg 0)
    let P1 := prodSet5 (L.reg 5) (R.reg 3)
    let P2 := prodSet5 (L.reg 6) (R.reg 2)
    let P3 := prodSet5 (L.reg 3) (R.reg 6)
    let P4 := prodSet5 (L.reg 2) (R.reg 5)
    Sep5 (m + n) P0 P1 ∧ Sep5 (m + n) P0 P2 ∧ Sep5 (m + n) P0 P3 ∧ Sep5 (m + n) P0 P4 ∧
    Sep5 (m + n) P1 P2 ∧ Sep5 (m + n) P1 P3 ∧ Sep5 (m + n) P1 P4 ∧
    Sep5 (m + n) P2 P3 ∧ Sep5 (m + n) P2 P4 ∧ Sep5 (m + n) P3 P4 := by
  refine ⟨prodSet5_sep_left (L.sep 0 5 rfl), prodSet5_sep_left (L.sep 0 6 rfl),
    prodSet5_sep_right (R.sep 0 6 rfl), prodSet5_sep_right (R.sep 0 5 rfl),
    prodSet5_sep_right (R.sep 3 2 rfl), prodSet5_sep_right (R.sep 3 6 rfl),
    prodSet5_sep_left (L.sep 5 2 rfl), prodSet5_sep_left (L.sep 6 3 rfl),
    prodSet5_sep_right (R.sep 2 5 rfl), prodSet5_sep_left (L.sep 3 2 rfl)⟩

noncomputable def hSys {m n : ℕ}
    (L S : ColoredSys m) (R : ColoredSys n) (hfr : SameFrame L S)
    (Ch ChSep Cv CvSep : Finset (Fin m → V5))
    (hCh : IsIndep5 m Ch) (hChSub : ChSep ⊆ Ch) (hChSep : Sep5 m ChSep (L.reg 1))
    (hCv : IsIndep5 m Cv) (hCvSub : CvSep ⊆ Cv) (hCvSep : Sep5 m CvSep (L.reg 1)) :
    ColoredSys (m + n) where
  reg c := match c with
    | ⟨0, _⟩ =>
      (((prodSet5 (L.reg 0) (R.reg 0) ∪ prodSet5 (L.reg 5) (R.reg 3)) ∪
        prodSet5 (L.reg 6) (R.reg 2)) ∪ prodSet5 (L.reg 3) (R.reg 6)) ∪
        prodSet5 (L.reg 2) (R.reg 5)
    | ⟨1, _⟩ =>
      (prodSet5 (S.reg 1) (R.reg 1) ∪ prodSet5 ChSep (R.reg 3)) ∪ prodSet5 CvSep (R.reg 2)
    | ⟨2, _⟩ =>
      prodSet5 (S.reg 2) (R.reg 1) ∪ prodSet5 (Ch \ ChSep) (R.reg 3)
    | ⟨3, _⟩ =>
      prodSet5 (S.reg 3) (R.reg 1) ∪ prodSet5 (Cv \ CvSep) (R.reg 2)
    | ⟨4, _⟩ =>
      prodSet5 (L.reg 4) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 4)
    | ⟨5, _⟩ =>
      prodSet5 (L.reg 5) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 6)
    | ⟨6, _⟩ =>
      prodSet5 (L.reg 6) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 5)
  indep c := by
    fin_cases c
    ·
      have hs := sep_pairs_B L R
      dsimp only at hs ⊢
      refine ((((prodSet5_indep (L.indep 0) (R.indep 0)).union
        (prodSet5_indep (L.indep 5) (R.indep 3)) hs.1).union
        (prodSet5_indep (L.indep 6) (R.indep 2))
        (hs.2.1.union_left hs.2.2.2.2.1)).union
        (prodSet5_indep (L.indep 3) (R.indep 6))
        ((hs.2.2.1.union_left hs.2.2.2.2.2.1).union_left hs.2.2.2.2.2.2.2.1)).union
        (prodSet5_indep (L.indep 2) (R.indep 5))
        (((hs.2.2.2.1.union_left hs.2.2.2.2.2.2.1).union_left hs.2.2.2.2.2.2.2.2.1).union_left
          hs.2.2.2.2.2.2.2.2.2)
    ·
      exact ((prodSet5_indep (S.indep 1) (R.indep 1)).union
        (prodSet5_indep (hCh.subset hChSub) (R.indep 3)) (prodSet5_sep_right (R.sep 1 3 rfl))).union
        (prodSet5_indep (hCv.subset hCvSub) (R.indep 2))
        ((prodSet5_sep_right (R.sep 1 2 rfl)).union_left (prodSet5_sep_right (R.sep 3 2 rfl)))
    ·
      exact (prodSet5_indep (S.indep 2) (R.indep 1)).union
        (prodSet5_indep (hCh.subset Finset.sdiff_subset) (R.indep 3))
        (prodSet5_sep_right (R.sep 1 3 rfl))
    ·
      exact (prodSet5_indep (S.indep 3) (R.indep 1)).union
        (prodSet5_indep (hCv.subset Finset.sdiff_subset) (R.indep 2))
        (prodSet5_sep_right (R.sep 1 2 rfl))
    ·
      exact (prodSet5_indep (L.indep 4) (R.indep 1)).union
        (prodSet5_indep (L.indep 1) (R.indep 4)) (prodSet5_sep_right (R.sep 1 4 rfl))
    ·
      exact (prodSet5_indep (L.indep 5) (R.indep 1)).union
        (prodSet5_indep (L.indep 1) (R.indep 6)) (prodSet5_sep_right (R.sep 1 6 rfl))
    ·
      exact (prodSet5_indep (L.indep 6) (R.indep 1)).union
        (prodSet5_indep (L.indep 1) (R.indep 5)) (prodSet5_sep_right (R.sep 1 5 rfl))
  sep a b hab := by
    have hO : L.reg 4 = S.reg 4 := hfr.2.1
    have hH : L.reg 5 = S.reg 5 := hfr.2.2.1
    have hV : L.reg 6 = S.reg 6 := hfr.2.2.2
    have hBO : Sep5 (m + n)
        ((((prodSet5 (L.reg 0) (R.reg 0) ∪ prodSet5 (L.reg 5) (R.reg 3)) ∪
          prodSet5 (L.reg 6) (R.reg 2)) ∪ prodSet5 (L.reg 3) (R.reg 6)) ∪
          prodSet5 (L.reg 2) (R.reg 5))
        (prodSet5 (L.reg 4) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 4)) := by
      refine ((((
        (prodSet5_sep_left (L.sep 0 4 rfl)).union_right (prodSet5_sep_right (R.sep 0 4 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_left (L.sep 5 1 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_left (L.sep 6 1 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 6 1 rfl)).union_right (prodSet5_sep_left (L.sep 3 1 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 5 1 rfl)).union_right (prodSet5_sep_left (L.sep 2 1 rfl)))
    have hBH : Sep5 (m + n)
        ((((prodSet5 (L.reg 0) (R.reg 0) ∪ prodSet5 (L.reg 5) (R.reg 3)) ∪
          prodSet5 (L.reg 6) (R.reg 2)) ∪ prodSet5 (L.reg 3) (R.reg 6)) ∪
          prodSet5 (L.reg 2) (R.reg 5))
        (prodSet5 (L.reg 5) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 6)) := by
      refine ((((
        (prodSet5_sep_left (L.sep 0 5 rfl)).union_right (prodSet5_sep_right (R.sep 0 6 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_left (L.sep 5 1 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_left (L.sep 6 1 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 6 1 rfl)).union_right (prodSet5_sep_left (L.sep 3 1 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 5 1 rfl)).union_right (prodSet5_sep_left (L.sep 2 1 rfl)))
    have hBV : Sep5 (m + n)
        ((((prodSet5 (L.reg 0) (R.reg 0) ∪ prodSet5 (L.reg 5) (R.reg 3)) ∪
          prodSet5 (L.reg 6) (R.reg 2)) ∪ prodSet5 (L.reg 3) (R.reg 6)) ∪
          prodSet5 (L.reg 2) (R.reg 5))
        (prodSet5 (L.reg 6) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 5)) := by
      refine ((((
        (prodSet5_sep_left (L.sep 0 6 rfl)).union_right (prodSet5_sep_right (R.sep 0 5 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_left (L.sep 5 1 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_left (L.sep 6 1 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 6 1 rfl)).union_right (prodSet5_sep_left (L.sep 3 1 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 5 1 rfl)).union_right (prodSet5_sep_left (L.sep 2 1 rfl)))
    have hNA : Sep5 (m + n)
        ((prodSet5 (S.reg 1) (R.reg 1) ∪ prodSet5 ChSep (R.reg 3)) ∪ prodSet5 CvSep (R.reg 2))
        (prodSet5 (S.reg 2) (R.reg 1) ∪ prodSet5 (Ch \ ChSep) (R.reg 3)) := by
      refine (((prodSet5_sep_left (S.sep 1 2 rfl)).union_right (prodSet5_sep_right (R.sep 1 3 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_left (hCh.sep_sdiff hChSub)))).union_left
        ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_right (R.sep 2 3 rfl)))
    have hND : Sep5 (m + n)
        ((prodSet5 (S.reg 1) (R.reg 1) ∪ prodSet5 ChSep (R.reg 3)) ∪ prodSet5 CvSep (R.reg 2))
        (prodSet5 (S.reg 3) (R.reg 1) ∪ prodSet5 (Cv \ CvSep) (R.reg 2)) := by
      refine (((prodSet5_sep_left (S.sep 1 3 rfl)).union_right (prodSet5_sep_right (R.sep 1 2 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_right (R.sep 3 2 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_left (hCv.sep_sdiff hCvSub)))
    have hNO : Sep5 (m + n)
        ((prodSet5 (S.reg 1) (R.reg 1) ∪ prodSet5 ChSep (R.reg 3)) ∪ prodSet5 CvSep (R.reg 2))
        (prodSet5 (L.reg 4) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 4)) := by
      refine (((prodSet5_sep_left (hO ▸ S.sep 1 4 rfl)).union_right (prodSet5_sep_right (R.sep 1 4 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_left hChSep))).union_left
        ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_left hCvSep))
    have hNH : Sep5 (m + n)
        ((prodSet5 (S.reg 1) (R.reg 1) ∪ prodSet5 ChSep (R.reg 3)) ∪ prodSet5 CvSep (R.reg 2))
        (prodSet5 (L.reg 5) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 6)) := by
      refine (((prodSet5_sep_left (hH ▸ S.sep 1 5 rfl)).union_right (prodSet5_sep_right (R.sep 1 6 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_right (R.sep 3 6 rfl)))).union_left
        ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_left hCvSep))
    have hNV : Sep5 (m + n)
        ((prodSet5 (S.reg 1) (R.reg 1) ∪ prodSet5 ChSep (R.reg 3)) ∪ prodSet5 CvSep (R.reg 2))
        (prodSet5 (L.reg 6) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 5)) := by
      refine (((prodSet5_sep_left (hV ▸ S.sep 1 6 rfl)).union_right (prodSet5_sep_right (R.sep 1 5 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_left hChSep))).union_left
        ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_right (R.sep 2 5 rfl)))
    have hAD : Sep5 (m + n)
        (prodSet5 (S.reg 2) (R.reg 1) ∪ prodSet5 (Ch \ ChSep) (R.reg 3))
        (prodSet5 (S.reg 3) (R.reg 1) ∪ prodSet5 (Cv \ CvSep) (R.reg 2)) := by
      refine ((prodSet5_sep_left (S.sep 2 3 rfl)).union_right (prodSet5_sep_right (R.sep 1 2 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_right (R.sep 3 2 rfl)))
    have hAH : Sep5 (m + n)
        (prodSet5 (S.reg 2) (R.reg 1) ∪ prodSet5 (Ch \ ChSep) (R.reg 3))
        (prodSet5 (L.reg 5) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 6)) := by
      refine ((prodSet5_sep_left (hH ▸ S.sep 2 5 rfl)).union_right (prodSet5_sep_right (R.sep 1 6 rfl))).union_left
        ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_right (R.sep 3 6 rfl)))
    have hDV : Sep5 (m + n)
        (prodSet5 (S.reg 3) (R.reg 1) ∪ prodSet5 (Cv \ CvSep) (R.reg 2))
        (prodSet5 (L.reg 6) (R.reg 1) ∪ prodSet5 (L.reg 1) (R.reg 5)) := by
      refine ((prodSet5_sep_left (hV ▸ S.sep 3 6 rfl)).union_right (prodSet5_sep_right (R.sep 1 5 rfl))).union_left
        ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_right (R.sep 2 5 rfl)))
    fin_cases a <;> fin_cases b <;> simp only [reqSep] at hab
    all_goals try exact Bool.noConfusion hab
    · exact hBO
    · exact hBH
    · exact hBV
    · exact hNA
    · exact hND
    · exact hNO
    · exact hNH
    · exact hNV
    · exact hNA.symm
    · exact hAD
    · exact hAH
    · exact hND.symm
    · exact hAD.symm
    · exact hDV
    · exact hBO.symm
    · exact hNO.symm
    · exact hBH.symm
    · exact hNH.symm
    · exact hAH.symm
    · exact hBV.symm
    · exact hNV.symm
    · exact hDV.symm

lemma hSys_sameFrame_sameLR {m n : ℕ}
    (L S1 S2 : ColoredSys m) (R : ColoredSys n)
    (hfr1 : SameFrame L S1) (hfr2 : SameFrame L S2)
    (Ch1 ChSep1 Cv1 CvSep1 Ch2 ChSep2 Cv2 CvSep2 : Finset (Fin m → V5))
    (hCh1 hChSub1 hChSep1 hCv1 hCvSub1 hCvSep1 hCh2 hChSub2 hChSep2 hCv2 hCvSub2 hCvSep2) :
    SameFrame
      (hSys L S1 R hfr1 Ch1 ChSep1 Cv1 CvSep1 hCh1 hChSub1 hChSep1 hCv1 hCvSub1 hCvSep1)
      (hSys L S2 R hfr2 Ch2 ChSep2 Cv2 CvSep2 hCh2 hChSub2 hChSep2 hCv2 hCvSub2 hCvSep2) :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma hSys_cards {m n : ℕ}
    (L S : ColoredSys m) (R : ColoredSys n) (hfr : SameFrame L S)
    (Ch ChSep Cv CvSep : Finset (Fin m → V5))
    (hCh : IsIndep5 m Ch) (hChSub : ChSep ⊆ Ch) (hChSep : Sep5 m ChSep (L.reg 1))
    (hCv : IsIndep5 m Cv) (hCvSub : CvSep ⊆ Cv) (hCvSep : Sep5 m CvSep (L.reg 1)) :
    let H := hSys L S R hfr Ch ChSep Cv CvSep hCh hChSub hChSep hCv hCvSub hCvSep
    (H.reg 0).card = (L.reg 0).card * (R.reg 0).card + (L.reg 5).card * (R.reg 3).card +
      (L.reg 6).card * (R.reg 2).card + (L.reg 3).card * (R.reg 6).card +
      (L.reg 2).card * (R.reg 5).card ∧
    (H.reg 1).card = (S.reg 1).card * (R.reg 1).card + ChSep.card * (R.reg 3).card +
      CvSep.card * (R.reg 2).card ∧
    (H.reg 2).card = (S.reg 2).card * (R.reg 1).card + (Ch.card - ChSep.card) * (R.reg 3).card ∧
    (H.reg 3).card = (S.reg 3).card * (R.reg 1).card + (Cv.card - CvSep.card) * (R.reg 2).card ∧
    (H.reg 4).card = (L.reg 4).card * (R.reg 1).card + (L.reg 1).card * (R.reg 4).card ∧
    (H.reg 5).card = (L.reg 5).card * (R.reg 1).card + (L.reg 1).card * (R.reg 6).card ∧
    (H.reg 6).card = (L.reg 6).card * (R.reg 1).card + (L.reg 1).card * (R.reg 5).card := by
  have hs := sep_pairs_B L R
  dsimp only at hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [hSys]
    rw [card_union_of_sep5 (((hs.2.2.2.1.union_left hs.2.2.2.2.2.2.1).union_left
          hs.2.2.2.2.2.2.2.2.1).union_left hs.2.2.2.2.2.2.2.2.2),
        card_union_of_sep5 ((hs.2.2.1.union_left hs.2.2.2.2.2.1).union_left hs.2.2.2.2.2.2.2.1),
        card_union_of_sep5 (hs.2.1.union_left hs.2.2.2.2.1),
        card_union_of_sep5 hs.1,
        prodSet5_card, prodSet5_card, prodSet5_card, prodSet5_card, prodSet5_card]
  · dsimp only [hSys]
    rw [card_union_of_sep5 ((prodSet5_sep_right (R.sep 1 2 rfl)).union_left
          (prodSet5_sep_right (R.sep 3 2 rfl))),
        card_union_of_sep5 (prodSet5_sep_right (R.sep 1 3 rfl)),
        prodSet5_card, prodSet5_card, prodSet5_card]
  · dsimp only [hSys]
    rw [card_union_of_sep5 (prodSet5_sep_right (R.sep 1 3 rfl)),
        prodSet5_card, prodSet5_card, Finset.card_sdiff_of_subset hChSub]
  · dsimp only [hSys]
    rw [card_union_of_sep5 (prodSet5_sep_right (R.sep 1 2 rfl)),
        prodSet5_card, prodSet5_card, Finset.card_sdiff_of_subset hCvSub]
  · dsimp only [hSys]
    rw [card_union_of_sep5 (prodSet5_sep_right (R.sep 1 4 rfl)), prodSet5_card, prodSet5_card]
  · dsimp only [hSys]
    rw [card_union_of_sep5 (prodSet5_sep_right (R.sep 1 6 rfl)), prodSet5_card, prodSet5_card]
  · dsimp only [hSys]
    rw [card_union_of_sep5 (prodSet5_sep_right (R.sep 1 5 rfl)), prodSet5_card, prodSet5_card]

lemma sep_of_sameFrame_outer_left {k : ℕ} {U V : ColoredSys k} (hfr : SameFrame U V)
    {a b : Fin 7} (ha : a = 0 ∨ a = 4 ∨ a = 5 ∨ a = 6) (hab : reqSep a b = true) :
    Sep5 k (U.reg a) (V.reg b) := by
  rcases ha with rfl | rfl | rfl | rfl
  · rw [hfr.1]; exact V.sep 0 b hab
  · rw [hfr.2.1]; exact V.sep 4 b hab
  · rw [hfr.2.2.1]; exact V.sep 5 b hab
  · rw [hfr.2.2.2]; exact V.sep 6 b hab

lemma sep_of_sameFrame_outer_right {k : ℕ} {U V : ColoredSys k} (hfr : SameFrame U V)
    {a b : Fin 7} (hb : b = 0 ∨ b = 4 ∨ b = 5 ∨ b = 6) (hab : reqSep a b = true) :
    Sep5 k (U.reg a) (V.reg b) := by
  rcases hb with rfl | rfl | rfl | rfl
  · rw [← hfr.1]; exact U.sep a 0 hab
  · rw [← hfr.2.1]; exact U.sep a 4 hab
  · rw [← hfr.2.2.1]; exact U.sep a 5 hab
  · rw [← hfr.2.2.2]; exact U.sep a 6 hab

lemma hSys_sep_cross_NA {m n : ℕ}
    (L S1 S2 : ColoredSys m) (R : ColoredSys n)
    (hfr1 : SameFrame L S1) (hfr2 : SameFrame L S2)
    (Ch ChSep Cv1 CvSep1 Cv2 CvSep2 : Finset (Fin m → V5))
    (hCh hChSub hChSep hCv1 hCvSub1 hCvSep1 hCv2 hCvSub2 hCvSep2)
    (hS : Sep5 m (S1.reg 1) (S2.reg 2)) :
    Sep5 (m + n)
      ((hSys L S1 R hfr1 Ch ChSep Cv1 CvSep1 hCh hChSub hChSep hCv1 hCvSub1 hCvSep1).reg 1)
      ((hSys L S2 R hfr2 Ch ChSep Cv2 CvSep2 hCh hChSub hChSep hCv2 hCvSub2 hCvSep2).reg 2) := by
  dsimp only [hSys]
  refine (((prodSet5_sep_left hS).union_right (prodSet5_sep_right (R.sep 1 3 rfl))).union_left
    ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_left (hCh.sep_sdiff hChSub)))).union_left
    ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_right (R.sep 2 3 rfl)))

lemma hSys_sep_cross_ND {m n : ℕ}
    (L S1 S2 : ColoredSys m) (R : ColoredSys n)
    (hfr1 : SameFrame L S1) (hfr2 : SameFrame L S2)
    (Ch1 ChSep1 Ch2 ChSep2 Cv CvSep : Finset (Fin m → V5))
    (hCh1 hChSub1 hChSep1 hCh2 hChSub2 hChSep2 hCv hCvSub hCvSep)
    (hS : Sep5 m (S1.reg 1) (S2.reg 3)) :
    Sep5 (m + n)
      ((hSys L S1 R hfr1 Ch1 ChSep1 Cv CvSep hCh1 hChSub1 hChSep1 hCv hCvSub hCvSep).reg 1)
      ((hSys L S2 R hfr2 Ch2 ChSep2 Cv CvSep hCh2 hChSub2 hChSep2 hCv hCvSub hCvSep).reg 3) := by
  dsimp only [hSys]
  refine (((prodSet5_sep_left hS).union_right (prodSet5_sep_right (R.sep 1 2 rfl))).union_left
    ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_right (R.sep 3 2 rfl)))).union_left
    ((prodSet5_sep_right (R.sep 2 1 rfl)).union_right (prodSet5_sep_left (hCv.sep_sdiff hCvSub)))

lemma hSys_sep_cross_AD {m n : ℕ}
    (L S1 S2 : ColoredSys m) (R : ColoredSys n)
    (hfr1 : SameFrame L S1) (hfr2 : SameFrame L S2)
    (Ch1 ChSep1 Cv1 CvSep1 Ch2 ChSep2 Cv2 CvSep2 : Finset (Fin m → V5))
    (hCh1 hChSub1 hChSep1 hCv1 hCvSub1 hCvSep1 hCh2 hChSub2 hChSep2 hCv2 hCvSub2 hCvSep2)
    (hS : Sep5 m (S1.reg 2) (S2.reg 3)) :
    Sep5 (m + n)
      ((hSys L S1 R hfr1 Ch1 ChSep1 Cv1 CvSep1 hCh1 hChSub1 hChSep1 hCv1 hCvSub1 hCvSep1).reg 2)
      ((hSys L S2 R hfr2 Ch2 ChSep2 Cv2 CvSep2 hCh2 hChSub2 hChSep2 hCv2 hCvSub2 hCvSep2).reg 3) := by
  dsimp only [hSys]
  refine ((prodSet5_sep_left hS).union_right (prodSet5_sep_right (R.sep 1 2 rfl))).union_left
    ((prodSet5_sep_right (R.sep 3 1 rfl)).union_right (prodSet5_sep_right (R.sep 3 2 rfl)))

noncomputable def ownCode {k : ℕ} (L : ColoredSys k) : Finset (Fin k → V5) :=
  L.reg 1 ∪ (L.reg 2 ∪ L.reg 3)

noncomputable def ownSep {k : ℕ} (L : ColoredSys k) : Finset (Fin k → V5) :=
  L.reg 2 ∪ L.reg 3

lemma ownCode_indep {k : ℕ} (L : ColoredSys k) : IsIndep5 k (ownCode L) :=
  (L.indep 1).union ((L.indep 2).union (L.indep 3) (L.sep 2 3 rfl))
    ((L.sep 1 2 rfl).union_right (L.sep 1 3 rfl))

lemma ownSep_subset {k : ℕ} (L : ColoredSys k) : ownSep L ⊆ ownCode L :=
  Finset.subset_union_right

lemma ownSep_sep_N {k : ℕ} (L : ColoredSys k) : Sep5 k (ownSep L) (L.reg 1) :=
  (L.sep 2 1 rfl).union_left (L.sep 3 1 rfl)

lemma ownCode_card {k : ℕ} (L : ColoredSys k) :
    (ownCode L).card = (L.reg 1).card + ((L.reg 2).card + (L.reg 3).card) := by
  rw [ownCode, card_union_of_sep5 ((L.sep 1 2 rfl).union_right (L.sep 1 3 rfl)),
      card_union_of_sep5 (L.sep 2 3 rfl)]

lemma ownSep_card {k : ℕ} (L : ColoredSys k) :
    (ownSep L).card = (L.reg 2).card + (L.reg 3).card :=
  card_union_of_sep5 (L.sep 2 3 rfl)

noncomputable def prodSys {m n : ℕ} (L : ColoredSys m) (R : ColoredSys n) : ColoredSys (m + n) :=
  hSys L L R (SameFrame.refl L) (ownCode L) (ownSep L) (ownCode L) (ownSep L)
    (ownCode_indep L) (ownSep_subset L) (ownSep_sep_N L)
    (ownCode_indep L) (ownSep_subset L) (ownSep_sep_N L)


def EvenParity (regN regAD : Finset V5) (k : ℕ) (x : Fin k → V5) : Prop :=
  (∀ i : Fin k, x i ∈ regN ∨ x i ∈ regAD) ∧
  Even (Finset.univ.filter fun i : Fin k => x i ∈ regAD).card

def OddParity (regN regAD : Finset V5) (k : ℕ) (x : Fin k → V5) : Prop :=
  (∀ i : Fin k, x i ∈ regN ∨ x i ∈ regAD) ∧
  Odd (Finset.univ.filter fun i : Fin k => x i ∈ regAD).card

def IsFlat (regN regAD : Finset V5) {k : ℕ} (S : ColoredSys k) : Prop :=
  (∀ x ∈ S.reg 1, EvenParity regN regAD k x) ∧
  (∀ x ∈ S.reg 2, OddParity regN regAD k x) ∧
  (∀ x ∈ S.reg 3, OddParity regN regAD k x)

lemma isFlat_flip {regN regAD : Finset V5} {k : ℕ} {L : ColoredSys k}
    (h : IsFlat regN regAD L) : IsFlat regN regAD (flipSys L) :=
  ⟨h.1, h.2.2, h.2.1⟩

private lemma filter_card_concat5 {m n : ℕ} (regAD : Finset V5)
    (a : Fin m → V5) (b : Fin n → V5) :
    (Finset.univ.filter fun i : Fin (m + n) => concat5 m n (a, b) i ∈ regAD).card =
      (Finset.univ.filter fun i : Fin m => a i ∈ regAD).card +
      (Finset.univ.filter fun j : Fin n => b j ∈ regAD).card := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) :=
    { toFun := Sum.elim (Fin.castAdd n) (Fin.natAdd m)
      invFun := Fin.addCases Sum.inl Sum.inr
      left_inv := fun s => by cases s <;> simp [Fin.addCases_left, Fin.addCases_right]
      right_inv := fun i => Fin.addCases (by simp [Fin.addCases_left]) (by simp [Fin.addCases_right]) i }
  let S := (Finset.univ.filter fun i : Fin m => a i ∈ regAD).disjSum
    (Finset.univ.filter fun j : Fin n => b j ∈ regAD)
  have hcard : (S.map e.toEmbedding).card =
      (Finset.univ.filter fun i : Fin m => a i ∈ regAD).card +
      (Finset.univ.filter fun j : Fin n => b j ∈ regAD).card := by
    rw [Finset.card_map, Finset.card_disjSum]
  rw [← hcard]
  congr 1
  ext x
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_disjSum, Equiv.toEmbedding_apply]
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    cases hs : e.symm x with
    | inl i =>
      left
      have hx' : x = Fin.castAdd n i := by rw [← e.apply_symm_apply x, hs]; rfl
      subst hx'
      simpa [concat5, Fin.addCases_left] using hx
    | inr j =>
      right
      have hx' : x = Fin.natAdd m j := by rw [← e.apply_symm_apply x, hs]; rfl
      subst hx'
      simpa [concat5, Fin.addCases_right] using hx
  · rintro ⟨s, hs, rfl⟩
    rcases s with i | j
    · simpa [e, concat5, Fin.addCases_left] using hs
    · simpa [e, concat5, Fin.addCases_right] using hs

private lemma concat5_mem_union {regN regAD : Finset V5} {m n : ℕ}
    {a : Fin m → V5} {b : Fin n → V5}
    (ha : ∀ i, a i ∈ regN ∨ a i ∈ regAD) (hb : ∀ j, b j ∈ regN ∨ b j ∈ regAD) :
    ∀ i : Fin (m + n), concat5 m n (a, b) i ∈ regN ∨ concat5 m n (a, b) i ∈ regAD := by
  intro i
  refine Fin.addCases (fun x => ?_) (fun y => ?_) i
  · simpa [concat5, Fin.addCases_left] using ha x
  · simpa [concat5, Fin.addCases_right] using hb y

lemma isFlat_prod {regN regAD : Finset V5} {m n : ℕ} {L : ColoredSys m} {R : ColoredSys n}
    (hL : IsFlat regN regAD L) (hR : IsFlat regN regAD R) :
    IsFlat regN regAD (prodSys L R) := by
  have hown_sdiff : ownCode L \ ownSep L ⊆ L.reg 1 := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨h1, h2⟩
    rcases Finset.mem_union.mp h1 with h | h
    · exact h
    · exact absurd h h2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    dsimp only [prodSys, hSys] at hx
    rcases Finset.mem_union.mp hx with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases mem_prodSet5.mp h1 with ⟨a, ha, b, hb, rfl⟩
        exact ⟨concat5_mem_union (hL.1 a ha).1 (hR.1 b hb).1, by
          rw [filter_card_concat5 regAD]; exact (hL.1 a ha).2.add (hR.1 b hb).2⟩
      · rcases mem_prodSet5.mp h2 with ⟨a, ha, b, hb, rfl⟩
        rcases Finset.mem_union.mp ha with haA | haD
        · exact ⟨concat5_mem_union (hL.2.1 a haA).1 (hR.2.2 b hb).1, by
            rw [filter_card_concat5 regAD]; exact (hL.2.1 a haA).2.add_odd (hR.2.2 b hb).2⟩
        · exact ⟨concat5_mem_union (hL.2.2 a haD).1 (hR.2.2 b hb).1, by
            rw [filter_card_concat5 regAD]; exact (hL.2.2 a haD).2.add_odd (hR.2.2 b hb).2⟩
    · rcases mem_prodSet5.mp h3 with ⟨a, ha, b, hb, rfl⟩
      rcases Finset.mem_union.mp ha with haA | haD
      · exact ⟨concat5_mem_union (hL.2.1 a haA).1 (hR.2.1 b hb).1, by
          rw [filter_card_concat5 regAD]; exact (hL.2.1 a haA).2.add_odd (hR.2.1 b hb).2⟩
      · exact ⟨concat5_mem_union (hL.2.2 a haD).1 (hR.2.1 b hb).1, by
          rw [filter_card_concat5 regAD]; exact (hL.2.2 a haD).2.add_odd (hR.2.1 b hb).2⟩
  · intro x hx
    dsimp only [prodSys, hSys] at hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases mem_prodSet5.mp h1 with ⟨a, ha, b, hb, rfl⟩
      exact ⟨concat5_mem_union (hL.2.1 a ha).1 (hR.1 b hb).1, by
        rw [filter_card_concat5 regAD]; exact (hL.2.1 a ha).2.add_even (hR.1 b hb).2⟩
    · rcases mem_prodSet5.mp h2 with ⟨a, ha, b, hb, rfl⟩
      have ha1 := hown_sdiff ha
      exact ⟨concat5_mem_union (hL.1 a ha1).1 (hR.2.2 b hb).1, by
        rw [filter_card_concat5 regAD]; exact (hL.1 a ha1).2.add_odd (hR.2.2 b hb).2⟩
  · intro x hx
    dsimp only [prodSys, hSys] at hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases mem_prodSet5.mp h1 with ⟨a, ha, b, hb, rfl⟩
      exact ⟨concat5_mem_union (hL.2.2 a ha).1 (hR.1 b hb).1, by
        rw [filter_card_concat5 regAD]; exact (hL.2.2 a ha).2.add_even (hR.1 b hb).2⟩
    · rcases mem_prodSet5.mp h2 with ⟨a, ha, b, hb, rfl⟩
      have ha1 := hown_sdiff ha
      exact ⟨concat5_mem_union (hL.1 a ha1).1 (hR.2.1 b hb).1, by
        rw [filter_card_concat5 regAD]; exact (hL.1 a ha1).2.add_odd (hR.2.1 b hb).2⟩

def SafeFromEven (evenSet5 oddSet5 : Finset V5) (k : ℕ) (y : Fin k → V5) : Prop :=
  (∃ i : Fin k, y i ∉ evenSet5 ∧ y i ∉ oddSet5) ∨
  ((∀ i : Fin k, (y i ∈ evenSet5 ∧ y i ∉ oddSet5) ∨ (y i ∉ evenSet5 ∧ y i ∈ oddSet5)) ∧
   Odd (Finset.univ.filter fun i : Fin k => y i ∈ oddSet5).card)

lemma safeFromEven_sep_evenParity {regN regAD evenSet5 oddSet5 : Finset V5}
    (hE : ∀ x ∈ regN, ∀ y : V5, adj5 y x → y ∈ evenSet5)
    (hO : ∀ x ∈ regAD, ∀ y : V5, adj5 y x → y ∈ oddSet5)
    {k : ℕ} {y x : Fin k → V5}
    (hy : SafeFromEven evenSet5 oddSet5 k y) (hx : EvenParity regN regAD k x) :
    ¬ AdjK y x := by
  intro hadj
  rcases hy with ⟨i, hneE, hneO⟩ | ⟨hdisj, hodd⟩
  · rcases hx.1 i with hxN | hxAD
    · exact hneE (hE (x i) hxN (y i) (hadj i))
    · exact hneO (hO (x i) hxAD (y i) (hadj i))
  · have hfilt : (Finset.univ.filter fun i : Fin k => y i ∈ oddSet5) =
        (Finset.univ.filter fun i : Fin k => x i ∈ regAD) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hyO
        rcases hx.1 i with hxN | hxAD
        · have hyE := hE (x i) hxN (y i) (hadj i)
          rcases hdisj i with ⟨_, hnotO⟩ | ⟨hnotE, _⟩
          · exact absurd hyO hnotO
          · exact absurd hyE hnotE
        · exact hxAD
      · intro hxAD
        exact hO (x i) hxAD (y i) (hadj i)
    rw [hfilt] at hodd
    exact Nat.not_even_iff_odd.mpr hodd hx.2

structure FlatSideCode (evenSet5 oddSet5 : Finset V5) (k : ℕ) where
  code : Finset (Fin k → V5)
  safeSub : Finset (Fin k → V5)
  indep : IsIndep5 k code
  sub : safeSub ⊆ code
  safe : ∀ y ∈ safeSub, SafeFromEven evenSet5 oddSet5 k y

lemma FlatSideCode.sep_of_isFlat {regN regAD evenSet5 oddSet5 : Finset V5}
    (hE : ∀ x ∈ regN, ∀ y : V5, adj5 y x → y ∈ evenSet5)
    (hO : ∀ x ∈ regAD, ∀ y : V5, adj5 y x → y ∈ oddSet5)
    {k : ℕ} (sc : FlatSideCode evenSet5 oddSet5 k) {L : ColoredSys k}
    (hL : IsFlat regN regAD L) : Sep5 k sc.safeSub (L.reg 1) :=
  fun y hy x hx => safeFromEven_sep_evenParity hE hO (sc.safe y hy) (hL.1 x hx)

end ShannonC7C9aLB
