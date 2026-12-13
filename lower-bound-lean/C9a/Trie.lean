module

public import C9a.Framework
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section


namespace ShannonC7C9aLB

open scoped Classical

def sep8b (a b : Fin 8) : Bool :=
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
  | 2, 7 | 7, 2 => true
  | 3, 6 | 6, 3 => true
  | 3, 7 | 7, 3 => true
  | 5, 7 | 7, 5 => true
  | _, _ => false

def CodeTrie : ℕ → Type
  | 0 => Unit
  | k + 1 => List (Fin 8 × CodeTrie k)

def trieSepList {k : ℕ} (sepChild : CodeTrie k → CodeTrie k → Bool) :
    List (Fin 8 × CodeTrie k) → List (Fin 8 × CodeTrie k) → Bool
  | [], _ => true
  | (a, c1) :: rest, ys =>
      ys.all (fun p => sep8b a p.1 || sepChild c1 p.2) && trieSepList sepChild rest ys

def trieSep : {k : ℕ} → CodeTrie k → CodeTrie k → Bool
  | 0, (), () => false
  | _ + 1, xs, ys => trieSepList trieSep xs ys

def trieIndepList {k : ℕ} (indChild : CodeTrie k → Bool)
    (sepChild : CodeTrie k → CodeTrie k → Bool) :
    List (Fin 8 × CodeTrie k) → Bool
  | [] => true
  | (a, c1) :: rest =>
      indChild c1 &&
      rest.all (fun p => sep8b a p.1 || sepChild c1 p.2) &&
      trieIndepList indChild sepChild rest

def trieIndep : {k : ℕ} → CodeTrie k → Bool
  | 0, () => true
  | _ + 1, xs => trieIndepList trieIndep trieSep xs

def cons5 (k : ℕ) : V5 × (Fin k → V5) ≃ (Fin (k + 1) → V5) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

lemma adjK_cons5_iff {k : ℕ} (p q : V5 × (Fin k → V5)) :
    AdjK (cons5 k p) (cons5 k q) ↔ adj5 p.1 q.1 ∧ AdjK p.2 q.2 := by
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · simpa [cons5] using h 0
    · simpa [cons5] using h j.succ
  · rintro ⟨h0, htail⟩ i
    refine Fin.cases ?_ ?_ i
    · simpa [cons5] using h0
    · intro j; simpa [cons5] using htail j

noncomputable def consSet {k : ℕ} (A : Finset V5) (B : Finset (Fin k → V5)) :
    Finset (Fin (k + 1) → V5) :=
  (A ×ˢ B).map (cons5 k).toEmbedding

lemma mem_consSet {k : ℕ} {A : Finset V5} {B : Finset (Fin k → V5)} {x : Fin (k + 1) → V5} :
    x ∈ consSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, cons5 k (a, b) = x := by
  simp only [consSet, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩

lemma consSet_card {k : ℕ} (A : Finset V5) (B : Finset (Fin k → V5)) :
    (consSet A B).card = A.card * B.card := by
  rw [consSet, Finset.card_map, Finset.card_product]

def IsIndep1 (S : Finset V5) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ adj5 u v

def Sep1 (A B : Finset V5) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, ¬ adj5 u v

lemma consSet_indep {k : ℕ} {A : Finset V5} {B : Finset (Fin k → V5)}
    (hA : IsIndep1 A) (hB : IsIndep5 k B) : IsIndep5 (k + 1) (consSet A B) := by
  intro u hu v hv hne hadj
  rcases mem_consSet.mp hu with ⟨a1, ha1, b1, hb1, rfl⟩
  rcases mem_consSet.mp hv with ⟨a2, ha2, b2, hb2, rfl⟩
  rw [adjK_cons5_iff] at hadj
  by_cases ha : a1 = a2
  · subst ha
    have hb : b1 ≠ b2 := fun h => hne (by subst h; rfl)
    exact hB b1 hb1 b2 hb2 hb hadj.2
  · exact hA a1 ha1 a2 ha2 ha hadj.1

lemma consSet_sep_head {k : ℕ} {A1 A2 : Finset V5} {B1 B2 : Finset (Fin k → V5)}
    (hA : Sep1 A1 A2) : Sep5 (k + 1) (consSet A1 B1) (consSet A2 B2) := by
  intro u hu v hv hadj
  rcases mem_consSet.mp hu with ⟨a1, ha1, _, _, rfl⟩
  rcases mem_consSet.mp hv with ⟨a2, ha2, _, _, rfl⟩
  rw [adjK_cons5_iff] at hadj
  exact hA a1 ha1 a2 ha2 hadj.1

lemma consSet_sep_tail {k : ℕ} {A1 A2 : Finset V5} {B1 B2 : Finset (Fin k → V5)}
    (hB : Sep5 k B1 B2) : Sep5 (k + 1) (consSet A1 B1) (consSet A2 B2) := by
  intro u hu v hv hadj
  rcases mem_consSet.mp hu with ⟨_, _, b1, hb1, rfl⟩
  rcases mem_consSet.mp hv with ⟨_, _, b2, hb2, rfl⟩
  rw [adjK_cons5_iff] at hadj
  exact hB b1 hb1 b2 hb2 hadj.2

noncomputable def trieDenote (regStar : Fin 8 → Finset V5) :
    {k : ℕ} → CodeTrie k → Finset (Fin k → V5)
  | 0, () => {Fin.elim0}
  | _ + 1, xs =>
      xs.foldr (fun p acc => consSet (regStar p.1) (trieDenote regStar p.2) ∪ acc) ∅

private lemma trieDenote_cons (regStar : Fin 8 → Finset V5) {k : ℕ}
    (a : Fin 8) (c : CodeTrie k) (rest : List (Fin 8 × CodeTrie k)) :
    trieDenote (k := k + 1) regStar ((a, c) :: rest) =
      consSet (regStar a) (trieDenote regStar c) ∪ trieDenote (k := k + 1) regStar rest := rfl

structure Seed8Family where
  reg : Fin 8 → Finset V5
  indep : ∀ a : Fin 8, IsIndep1 (reg a)
  sep : ∀ a b : Fin 8, sep8b a b = true → Sep1 (reg a) (reg b)

private lemma sep_of_all_list (F : Seed8Family) {k : ℕ}
    (ihSep : ∀ t1 t2 : CodeTrie k, trieSep t1 t2 = true →
      Sep5 k (trieDenote F.reg t1) (trieDenote F.reg t2))
    (a : Fin 8) (c1 : CodeTrie k) :
    ∀ ys : List (Fin 8 × CodeTrie k),
      ys.all (fun p => sep8b a p.1 || trieSep c1 p.2) = true →
      Sep5 (k + 1) (consSet (F.reg a) (trieDenote F.reg c1))
        (trieDenote (k := k + 1) F.reg ys)
  | [], _ => Sep5.empty_right _
  | (b, c2) :: ys, hall => by
      simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hall
      rw [trieDenote_cons]
      refine Sep5.union_right ?_ (sep_of_all_list F ihSep a c1 ys hall.2)
      rcases hall.1 with hsep8 | hsepC
      · exact consSet_sep_head (F.sep a b hsep8)
      · exact consSet_sep_tail (ihSep c1 c2 hsepC)

lemma trieSep_succ {k : ℕ} (xs ys : List (Fin 8 × CodeTrie k)) :
    trieSep (k := k + 1) xs ys = trieSepList trieSep xs ys := rfl

lemma trieIndep_succ {k : ℕ} (xs : List (Fin 8 × CodeTrie k)) :
    trieIndep (k := k + 1) xs = trieIndepList trieIndep trieSep xs := rfl

lemma trieSep_sound (F : Seed8Family) :
    ∀ {k : ℕ} (t1 t2 : CodeTrie k), trieSep t1 t2 = true →
      Sep5 k (trieDenote F.reg t1) (trieDenote F.reg t2)
  | 0, (), (), h => Bool.noConfusion h
  | k + 1, xs, ys, h => by
      induction xs with
      | nil => exact Sep5.empty_left _
      | cons hd tl ih =>
        rcases hd with ⟨a, c1⟩
        simp only [trieSep, trieSepList, Bool.and_eq_true] at h
        rw [trieDenote_cons]
        exact Sep5.union_left
          (sep_of_all_list F (fun u v huv => trieSep_sound F u v huv) a c1 ys h.1)
          (ih h.2)

lemma trieIndep_sound (F : Seed8Family) :
    ∀ {k : ℕ} (t : CodeTrie k), trieIndep t = true →
      IsIndep5 k (trieDenote F.reg t)
  | 0, (), _ => by
      intro u hu v hv hne
      simp only [trieDenote, Finset.mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) hne
  | k + 1, xs, h => by
      induction xs with
      | nil => exact IsIndep5.empty _
      | cons hd tl ih =>
        rcases hd with ⟨a, c1⟩
        simp only [trieIndep, trieIndepList, Bool.and_eq_true] at h
        rw [trieDenote_cons]
        exact (consSet_indep (F.indep a) (trieIndep_sound F c1 h.1.1)).union
          (ih h.2)
          (sep_of_all_list F (fun u v huv => trieSep_sound F u v huv) a c1 tl h.1.2)


structure Profile5 where
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℤ

def trieCount (prof : Fin 8 → Profile5) : {k : ℕ} → CodeTrie k → (ℕ × ℕ × ℕ × ℤ)
  | 0, () => (1, 1, 1, 1)
  | _ + 1, xs =>
      xs.foldr (fun p acc =>
        let r := trieCount prof p.2
        let pr := prof p.1
        (pr.n0 * r.1 + acc.1,
         pr.n1 * r.2.1 + acc.2.1,
         pr.n2 * r.2.2.1 + acc.2.2.1,
         pr.n3 * r.2.2.2 + acc.2.2.2)) (0, 0, 0, 0)

lemma trieCount_succ (prof : Fin 8 → Profile5) {k : ℕ} (xs : List (Fin 8 × CodeTrie k)) :
    trieCount prof (k := k + 1) xs =
      xs.foldr (fun p acc =>
        let r := trieCount prof p.2
        let pr := prof p.1
        (pr.n0 * r.1 + acc.1,
         pr.n1 * r.2.1 + acc.2.1,
         pr.n2 * r.2.2.1 + acc.2.2.1,
         pr.n3 * r.2.2.2 + acc.2.2.2)) (0, 0, 0, 0) := rfl

def AllEO (E O : Finset V5) (k : ℕ) (y : Fin k → V5) : Prop :=
  ∀ i : Fin k, y i ∈ E ∨ y i ∈ O

def PureEO (E O : Finset V5) (k : ℕ) (y : Fin k → V5) : Prop :=
  ∀ i : Fin k, (y i ∈ E ∧ y i ∉ O) ∨ (y i ∉ E ∧ y i ∈ O)

def EvenPure (E O : Finset V5) (k : ℕ) (y : Fin k → V5) : Prop :=
  PureEO E O k y ∧ Even (Finset.univ.filter fun i : Fin k => y i ∈ O).card

def OddPure (E O : Finset V5) (k : ℕ) (y : Fin k → V5) : Prop :=
  PureEO E O k y ∧ Odd (Finset.univ.filter fun i : Fin k => y i ∈ O).card

def ProfileMatches (E O : Finset V5) (S : Finset V5) (pr : Profile5) : Prop :=
  S.card = pr.n0 ∧
  (S.filter fun y => y ∈ E ∨ y ∈ O).card = pr.n1 ∧
  (S.filter fun y => y ∈ E ∧ y ∉ O).card + (S.filter fun y => y ∉ E ∧ y ∈ O).card = pr.n2 ∧
  ((S.filter fun y => y ∈ E ∧ y ∉ O).card : ℤ) -
    ((S.filter fun y => y ∉ E ∧ y ∈ O).card : ℤ) = pr.n3

private lemma filter_cons5_card {k : ℕ} (O : Finset V5) (a : V5) (b : Fin k → V5) :
    (Finset.univ.filter fun i : Fin (k + 1) => cons5 k (a, b) i ∈ O).card =
      (if a ∈ O then 1 else 0) + (Finset.univ.filter fun j : Fin k => b j ∈ O).card := by
  let T := (Finset.univ.filter fun j : Fin k => b j ∈ O).map (Fin.succEmb k)
  have hdisj : (0 : Fin (k + 1)) ∉ T := by simp [T]
  by_cases ha : a ∈ O
  · have heq : (Finset.univ.filter fun i : Fin (k + 1) => cons5 k (a, b) i ∈ O) = insert 0 T := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · constructor
        · intro _; exact Finset.mem_insert_self 0 T
        · intro _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [cons5] using ha⟩
      · constructor
        · intro hi
          have hmem : b j ∈ O := by simpa [cons5] using (Finset.mem_filter.mp hi).2
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
        · intro hi
          rcases Finset.mem_insert.mp hi with h0 | hm
          · exact absurd h0 (Fin.succ_ne_zero j)
          · rcases Finset.mem_map.mp hm with ⟨j', hj', heq'⟩
            have hjj : j' = j := Fin.succ_injective _ heq'
            subst hjj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [cons5] using (Finset.mem_filter.mp hj').2⟩
    rw [heq, Finset.card_insert_of_notMem hdisj, Finset.card_map]
    simp [ha, add_comm]
  · have heq : (Finset.univ.filter fun i : Fin (k + 1) => cons5 k (a, b) i ∈ O) = T := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · constructor
        · intro hi; exact absurd (by simpa [cons5] using (Finset.mem_filter.mp hi).2) ha
        · intro hm; exact absurd hm hdisj
      · constructor
        · intro hi
          have hmem : b j ∈ O := by simpa [cons5] using (Finset.mem_filter.mp hi).2
          exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
        · intro hm
          rcases Finset.mem_map.mp hm with ⟨j', hj', heq'⟩
          have hjj : j' = j := Fin.succ_injective _ heq'
          subst hjj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [cons5] using (Finset.mem_filter.mp hj').2⟩
    rw [heq, Finset.card_map]
    simp [ha]

private lemma consSet_filter_allEO (E O : Finset V5) {k : ℕ}
    (A : Finset V5) (B : Finset (Fin k → V5)) :
    (consSet A B).filter (AllEO E O (k + 1)) =
      consSet (A.filter fun y => y ∈ E ∨ y ∈ O) (B.filter (AllEO E O k)) := by
  ext x
  simp only [Finset.mem_filter, mem_consSet, AllEO]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hall⟩
    refine ⟨a, ⟨ha, ?_⟩, b, ⟨hb, fun j => ?_⟩, rfl⟩
    · simpa [cons5] using hall 0
    · simpa [cons5] using hall j.succ
  · rintro ⟨a, ⟨ha, haEO⟩, b, ⟨hb, hbEO⟩, rfl⟩
    refine ⟨⟨a, ha, b, hb, rfl⟩, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa [cons5] using haEO
    · intro j; simpa [cons5] using hbEO j

private lemma consSet_filter_evenPure (E O : Finset V5) {k : ℕ}
    (A : Finset V5) (B : Finset (Fin k → V5)) :
    (consSet A B).filter (EvenPure E O (k + 1)) =
      consSet (A.filter fun y => y ∈ E ∧ y ∉ O) (B.filter (EvenPure E O k)) ∪
      consSet (A.filter fun y => y ∉ E ∧ y ∈ O) (B.filter (OddPure E O k)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, mem_consSet, EvenPure, OddPure, PureEO]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, ⟨hpure, hev⟩⟩
    have h0 : (a ∈ E ∧ a ∉ O) ∨ (a ∉ E ∧ a ∈ O) := by simpa [cons5] using hpure 0
    have htail : ∀ j : Fin k, (b j ∈ E ∧ b j ∉ O) ∨ (b j ∉ E ∧ b j ∈ O) :=
      fun j => by simpa [cons5] using hpure j.succ
    rw [filter_cons5_card] at hev
    rcases h0 with ⟨haE, haO⟩ | ⟨haE, haO⟩
    · left
      simp only [haO, ↓reduceIte, zero_add] at hev
      exact ⟨a, ⟨ha, haE, haO⟩, b, ⟨hb, htail, hev⟩, rfl⟩
    · right
      simp only [haO, ↓reduceIte] at hev
      have hodd : Odd (Finset.univ.filter fun j : Fin k => b j ∈ O).card := by
        rcases Nat.even_or_odd (Finset.univ.filter fun j : Fin k => b j ∈ O).card with he | ho
        · exfalso; exact Nat.not_even_iff_odd.mpr (by simpa [add_comm] using he.add_odd odd_one) hev
        · exact ho
      exact ⟨a, ⟨ha, haE, haO⟩, b, ⟨hb, htail, hodd⟩, rfl⟩
  · rintro (⟨a, ⟨ha, haE, haO⟩, b, ⟨hb, htail, hev⟩, rfl⟩ |
            ⟨a, ⟨ha, haE, haO⟩, b, ⟨hb, htail, hodd⟩, rfl⟩)
    · refine ⟨⟨a, ha, b, hb, rfl⟩, ⟨fun i => Fin.cases (by simpa [cons5] using Or.inl ⟨haE, haO⟩)
        (fun j => by simpa [cons5] using htail j) i, ?_⟩⟩
      rw [filter_cons5_card]; simp only [haO, ↓reduceIte, zero_add]; exact hev
    · refine ⟨⟨a, ha, b, hb, rfl⟩, ⟨fun i => Fin.cases (by simpa [cons5] using Or.inr ⟨haE, haO⟩)
        (fun j => by simpa [cons5] using htail j) i, ?_⟩⟩
      rw [filter_cons5_card]; simp only [haO, ↓reduceIte]; exact odd_one.add_odd hodd

private lemma consSet_filter_oddPure (E O : Finset V5) {k : ℕ}
    (A : Finset V5) (B : Finset (Fin k → V5)) :
    (consSet A B).filter (OddPure E O (k + 1)) =
      consSet (A.filter fun y => y ∈ E ∧ y ∉ O) (B.filter (OddPure E O k)) ∪
      consSet (A.filter fun y => y ∉ E ∧ y ∈ O) (B.filter (EvenPure E O k)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, mem_consSet, EvenPure, OddPure, PureEO]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, ⟨hpure, hodd⟩⟩
    have h0 : (a ∈ E ∧ a ∉ O) ∨ (a ∉ E ∧ a ∈ O) := by simpa [cons5] using hpure 0
    have htail : ∀ j : Fin k, (b j ∈ E ∧ b j ∉ O) ∨ (b j ∉ E ∧ b j ∈ O) :=
      fun j => by simpa [cons5] using hpure j.succ
    rw [filter_cons5_card] at hodd
    rcases h0 with ⟨haE, haO⟩ | ⟨haE, haO⟩
    · left
      simp only [haO, ↓reduceIte, zero_add] at hodd
      exact ⟨a, ⟨ha, haE, haO⟩, b, ⟨hb, htail, hodd⟩, rfl⟩
    · right
      simp only [haO, ↓reduceIte] at hodd
      have hev : Even (Finset.univ.filter fun j : Fin k => b j ∈ O).card := by
        rcases Nat.even_or_odd (Finset.univ.filter fun j : Fin k => b j ∈ O).card with he | ho
        · exact he
        · exfalso; exact Nat.not_even_iff_odd.mpr hodd (odd_one.add_odd ho)
      exact ⟨a, ⟨ha, haE, haO⟩, b, ⟨hb, htail, hev⟩, rfl⟩
  · rintro (⟨a, ⟨ha, haE, haO⟩, b, ⟨hb, htail, hodd⟩, rfl⟩ |
            ⟨a, ⟨ha, haE, haO⟩, b, ⟨hb, htail, hev⟩, rfl⟩)
    · refine ⟨⟨a, ha, b, hb, rfl⟩, ⟨fun i => Fin.cases (by simpa [cons5] using Or.inl ⟨haE, haO⟩)
        (fun j => by simpa [cons5] using htail j) i, ?_⟩⟩
      rw [filter_cons5_card]; simp only [haO, ↓reduceIte, zero_add]; exact hodd
    · refine ⟨⟨a, ha, b, hb, rfl⟩, ⟨fun i => Fin.cases (by simpa [cons5] using Or.inr ⟨haE, haO⟩)
        (fun j => by simpa [cons5] using htail j) i, ?_⟩⟩
      rw [filter_cons5_card]; simp only [haO, ↓reduceIte]; exact odd_one.add_even hev

private lemma disjoint_consSet_head {k : ℕ} {A1 A2 : Finset V5} {B1 B2 : Finset (Fin k → V5)}
    (h : Disjoint A1 A2) : Disjoint (consSet A1 B1) (consSet A2 B2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases mem_consSet.mp hx1 with ⟨a1, ha1, b1, _, rfl⟩
  rcases mem_consSet.mp hx2 with ⟨a2, ha2, b2, _, heq⟩
  have h12 : a1 = a2 := by
    have := congrArg (fun f => f 0) heq
    simpa [cons5] using this.symm
  subst h12
  exact Finset.disjoint_left.mp h ha1 ha2

lemma trieCount_sound (F : Seed8Family) (E O : Finset V5) (prof : Fin 8 → Profile5)
    (hprof : ∀ a : Fin 8, ProfileMatches E O (F.reg a) (prof a)) :
    ∀ {k : ℕ} (t : CodeTrie k), trieIndep t = true →
      let S := trieDenote F.reg t
      let r := trieCount prof t
      S.card = r.1 ∧
      (S.filter (AllEO E O k)).card = r.2.1 ∧
      (S.filter (EvenPure E O k)).card + (S.filter (OddPure E O k)).card = r.2.2.1 ∧
      ((S.filter (EvenPure E O k)).card : ℤ) - ((S.filter (OddPure E O k)).card : ℤ) = r.2.2.2
  | 0, (), _ => by
      dsimp only [trieDenote, trieCount]
      have h1 : ({Fin.elim0} : Finset (Fin 0 → V5)).filter (AllEO E O 0) = {Fin.elim0} := by
        ext x; simp [AllEO]
      have h2 : ({Fin.elim0} : Finset (Fin 0 → V5)).filter (EvenPure E O 0) = {Fin.elim0} := by
        ext x; simp [EvenPure, PureEO]
      have h3 : ({Fin.elim0} : Finset (Fin 0 → V5)).filter (OddPure E O 0) = ∅ := by
        ext x; simp [OddPure, PureEO]
      rw [h1, h2, h3]
      simp
  | k + 1, xs, h => by
      induction xs with
      | nil =>
        dsimp only [trieDenote, trieCount, List.foldr]
        simp
      | cons hd tl ih =>
        rcases hd with ⟨a, c1⟩
        simp only [trieIndep, trieIndepList, Bool.and_eq_true] at h
        have hsep : Sep5 (k + 1) (consSet (F.reg a) (trieDenote F.reg c1))
            (trieDenote (k := k + 1) F.reg tl) :=
          sep_of_all_list F (fun u v huv => trieSep_sound F u v huv) a c1 tl h.1.2
        have hdisj : Disjoint (consSet (F.reg a) (trieDenote F.reg c1))
            (trieDenote (k := k + 1) F.reg tl) := hsep.disjoint
        have ih1 := trieCount_sound F E O prof hprof c1 h.1.1
        have iht := ih h.2
        rcases hprof a with ⟨hn0, hn1, hn2, hn3⟩
        set A := F.reg a
        set B := trieDenote F.reg c1
        set T := trieDenote (k := k + 1) F.reg tl
        have hdisjEO : Disjoint ((consSet A B).filter (AllEO E O (k + 1)))
            (T.filter (AllEO E O (k + 1))) :=
          hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hdisjEv : Disjoint ((consSet A B).filter (EvenPure E O (k + 1)))
            (T.filter (EvenPure E O (k + 1))) :=
          hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hdisjOd : Disjoint ((consSet A B).filter (OddPure E O (k + 1)))
            (T.filter (OddPure E O (k + 1))) :=
          hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hdisjA : Disjoint (A.filter fun y => y ∈ E ∧ y ∉ O)
            (A.filter fun y => y ∉ E ∧ y ∈ O) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2.2
        have hEvCard : ((consSet A B).filter (EvenPure E O (k + 1))).card =
            (A.filter fun y => y ∈ E ∧ y ∉ O).card * (B.filter (EvenPure E O k)).card +
            (A.filter fun y => y ∉ E ∧ y ∈ O).card * (B.filter (OddPure E O k)).card := by
          rw [consSet_filter_evenPure, Finset.card_union_of_disjoint (disjoint_consSet_head hdisjA),
              consSet_card, consSet_card]
        have hOdCard : ((consSet A B).filter (OddPure E O (k + 1))).card =
            (A.filter fun y => y ∈ E ∧ y ∉ O).card * (B.filter (OddPure E O k)).card +
            (A.filter fun y => y ∉ E ∧ y ∈ O).card * (B.filter (EvenPure E O k)).card := by
          rw [consSet_filter_oddPure, Finset.card_union_of_disjoint (disjoint_consSet_head hdisjA),
              consSet_card, consSet_card]
        rw [trieDenote_cons]
        dsimp only [trieCount, List.foldr] at ih1 iht ⊢
        refine ⟨?_, ?_, ?_, ?_⟩
        · change (consSet A B ∪ T).card = _
          rw [Finset.card_union_of_disjoint hdisj, consSet_card, hn0, ih1.1, iht.1]
        · change ((consSet A B ∪ T).filter (AllEO E O (k + 1))).card = _
          rw [Finset.filter_union, Finset.card_union_of_disjoint hdisjEO,
              consSet_filter_allEO, consSet_card, hn1, ih1.2.1, iht.2.1]
        · change ((consSet A B ∪ T).filter (EvenPure E O (k + 1))).card +
              ((consSet A B ∪ T).filter (OddPure E O (k + 1))).card = _
          rw [Finset.filter_union, Finset.card_union_of_disjoint hdisjEv,
              Finset.filter_union, Finset.card_union_of_disjoint hdisjOd,
              hEvCard, hOdCard]
          have hmul :
              ((A.filter fun y => y ∈ E ∧ y ∉ O).card + (A.filter fun y => y ∉ E ∧ y ∈ O).card) *
              ((B.filter (EvenPure E O k)).card + (B.filter (OddPure E O k)).card) =
              ((A.filter fun y => y ∈ E ∧ y ∉ O).card * (B.filter (EvenPure E O k)).card +
               (A.filter fun y => y ∉ E ∧ y ∈ O).card * (B.filter (OddPure E O k)).card) +
              ((A.filter fun y => y ∈ E ∧ y ∉ O).card * (B.filter (OddPure E O k)).card +
               (A.filter fun y => y ∉ E ∧ y ∈ O).card * (B.filter (EvenPure E O k)).card) := by
            ring
          rw [← hn2, ← ih1.2.2.1, ← iht.2.2.1]; linarith
        · change (((consSet A B ∪ T).filter (EvenPure E O (k + 1))).card : ℤ) -
              (((consSet A B ∪ T).filter (OddPure E O (k + 1))).card : ℤ) = _
          rw [Finset.filter_union, Finset.card_union_of_disjoint hdisjEv,
              Finset.filter_union, Finset.card_union_of_disjoint hdisjOd,
              hEvCard, hOdCard]
          push_cast
          rw [← hn3, ← ih1.2.2.2, ← iht.2.2.2]
          ring

noncomputable def flatSideCodeOfTrie (F : Seed8Family) (E O : Finset V5)
    (prof : Fin 8 → Profile5) (hprof : ∀ a : Fin 8, ProfileMatches E O (F.reg a) (prof a))
    {k : ℕ} (t : CodeTrie k) (hind : trieIndep t = true) :
    { sc : FlatSideCode E O k //
      sc.code.card = (trieCount prof t).1 ∧
      2 * sc.safeSub.card =
        2 * ((trieCount prof t).1 - (trieCount prof t).2.1) +
        ((trieCount prof t).2.2.1 - (trieCount prof t).2.2.2).toNat } := by
  let S := trieDenote F.reg t
  let safeSub := S.filter (SafeFromEven E O k)
  have hcnt := trieCount_sound F E O prof hprof t hind
  have hsafe_split : safeSub =
      (S.filter fun y => ¬ AllEO E O k y) ∪ (S.filter (OddPure E O k)) := by
    ext y
    simp only [safeSub, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hy, h1 | h2⟩
      · left; exact ⟨hy, fun hall => by rcases h1 with ⟨i, hE, hO⟩; rcases hall i with h | h <;> contradiction⟩
      · right; exact ⟨hy, h2⟩
    · rintro (⟨hy, hnot⟩ | ⟨hy, h2⟩)
      · refine ⟨hy, Or.inl ?_⟩
        simp only [AllEO] at hnot
        push Not at hnot
        exact hnot
      · exact ⟨hy, Or.inr h2⟩
  have hdisj : Disjoint (S.filter fun y => ¬ AllEO E O k y) (S.filter (OddPure E O k)) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Finset.mem_filter] at h1 h2
    apply h1.2
    intro i
    rcases h2.2.1 i with ⟨hE, _⟩ | ⟨_, hO⟩
    · exact Or.inl hE
    · exact Or.inr hO
  have hcompl : (S.filter fun y => ¬ AllEO E O k y).card + (S.filter (AllEO E O k)).card = S.card := by
    have hun : (S.filter fun y => ¬ AllEO E O k y) ∪ (S.filter (AllEO E O k)) = S := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : AllEO E O k y <;> simp [h]
    have hdj : Disjoint (S.filter fun y => ¬ AllEO E O k y) (S.filter (AllEO E O k)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdj, hun]
  have h1 : S.card = (trieCount prof t).1 := hcnt.1
  have h2 : (S.filter (AllEO E O k)).card = (trieCount prof t).2.1 := hcnt.2.1
  have hsafe_card : safeSub.card =
      ((trieCount prof t).1 - (trieCount prof t).2.1) + (S.filter (OddPure E O k)).card := by
    rw [hsafe_split, Finset.card_union_of_disjoint hdisj]
    omega
  have hodd_2x : 2 * (S.filter (OddPure E O k)).card =
      ((trieCount prof t).2.2.1 - (trieCount prof t).2.2.2).toNat := by
    have hsum : ((S.filter (EvenPure E O k)).card : ℤ) + ((S.filter (OddPure E O k)).card : ℤ) =
        ((trieCount prof t).2.2.1 : ℤ) := by exact_mod_cast hcnt.2.2.1
    have hdiff : ((S.filter (EvenPure E O k)).card : ℤ) - ((S.filter (OddPure E O k)).card : ℤ) =
        (trieCount prof t).2.2.2 := hcnt.2.2.2
    have h2z : ((2 * (S.filter (OddPure E O k)).card : ℕ) : ℤ) =
        ((trieCount prof t).2.2.1 : ℤ) - (trieCount prof t).2.2.2 := by
      push_cast; linarith
    omega
  refine ⟨⟨S, safeSub, trieIndep_sound F t hind, Finset.filter_subset _ _,
    fun y hy => (Finset.mem_filter.mp hy).2⟩, h1, ?_⟩
  dsimp only
  rw [hsafe_card, mul_add, hodd_2x]

noncomputable def mkFlatSideCodeOfTrie (F : Seed8Family) (E O : Finset V5)
    {k : ℕ} (t : CodeTrie k) (hind : trieIndep t = true) : FlatSideCode E O k where
  code := trieDenote F.reg t
  safeSub := (trieDenote F.reg t).filter (SafeFromEven E O k)
  indep := trieIndep_sound F t hind
  sub := Finset.filter_subset _ _
  safe _ hy := (Finset.mem_filter.mp hy).2

lemma mkFlatSideCodeOfTrie_cards (F : Seed8Family) (E O : Finset V5)
    (prof : Fin 8 → Profile5) (hprof : ∀ a : Fin 8, ProfileMatches E O (F.reg a) (prof a))
    {k : ℕ} (t : CodeTrie k) (hind : trieIndep t = true)
    {j q : ℕ}
    (hj : (trieCount prof t).1 = j)
    (hq : 2 * ((trieCount prof t).1 - (trieCount prof t).2.1) +
      ((trieCount prof t).2.2.1 - (trieCount prof t).2.2.2).toNat = 2 * q) :
    (mkFlatSideCodeOfTrie F E O t hind).code.card = j ∧
    (mkFlatSideCodeOfTrie F E O t hind).safeSub.card = q := by
  have h := (flatSideCodeOfTrie F E O prof hprof t hind).2
  have h1 : (mkFlatSideCodeOfTrie F E O t hind).code.card = (trieCount prof t).1 := h.1
  have h2 : 2 * (mkFlatSideCodeOfTrie F E O t hind).safeSub.card =
      2 * ((trieCount prof t).1 - (trieCount prof t).2.1) +
      ((trieCount prof t).2.2.1 - (trieCount prof t).2.2.2).toNat := h.2
  exact ⟨h1.trans hj, by omega⟩

end ShannonC7C9aLB
