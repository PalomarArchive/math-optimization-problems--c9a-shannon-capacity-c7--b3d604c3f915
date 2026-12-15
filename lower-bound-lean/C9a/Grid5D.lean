module

public import C9a.Trie

@[expose] public section

/-!
5-dimensional base-7 coordinate decoding and grid-parity predicates.
Adapted from `ShannonBounds/BaseC7Data.lean` in `spectra-research/shannon-capacity-lean`
(Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam, Apache-2.0, commit
`aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`); modified by G. Du (2026).
-/

namespace ShannonC7C9aLB

open scoped Classical

def decode5 (v : ℕ) : V5 :=
  fun i => match i with
    | ⟨0, _⟩ => ⟨v % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨1, _⟩ => ⟨(v / 7) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨2, _⟩ => ⟨(v / 49) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨3, _⟩ => ⟨(v / 343) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨4, _⟩ => ⟨(v / 2401) % 7, Nat.mod_lt _ (by omega)⟩

lemma decode5_inj {a b : ℕ} (ha : a < 16807) (hb : b < 16807) (h : decode5 a = decode5 b) :
    a = b := by
  have h0 : a % 7 = b % 7 := congrArg (fun f => (f 0).val) h
  have h1 : (a / 7) % 7 = (b / 7) % 7 := congrArg (fun f => (f 1).val) h
  have h2 : (a / 49) % 7 = (b / 49) % 7 := congrArg (fun f => (f 2).val) h
  have h3 : (a / 343) % 7 = (b / 343) % 7 := congrArg (fun f => (f 3).val) h
  have h4 : (a / 2401) % 7 = (b / 2401) % 7 := congrArg (fun f => (f 4).val) h
  omega

def adjDig (x y : ℕ) : Bool :=
  x == y || (x + 1) % 7 == y || (y + 1) % 7 == x

lemma adjDig_eq_adjC7b (a b : Fin 7) : adjDig a.val b.val = adjC7b a b := by
  fin_cases a <;> fin_cases b <;> rfl

def adjNat5 (a b : ℕ) : Bool :=
  adjDig (a % 7) (b % 7) &&
  adjDig ((a / 7) % 7) ((b / 7) % 7) &&
  adjDig ((a / 49) % 7) ((b / 49) % 7) &&
  adjDig ((a / 343) % 7) ((b / 343) % 7) &&
  adjDig ((a / 2401) % 7) ((b / 2401) % 7)

lemma adjNat5_eq_true_iff (a b : ℕ) : adjNat5 a b = true ↔ adj5 (decode5 a) (decode5 b) := by
  rw [← adj5b_eq_true_iff]
  simp only [adjNat5, adj5b, decode5, ← adjDig_eq_adjC7b]

def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictSorted (b :: rest)

private lemma not_mem_of_lt_sorted : ∀ {a : ℕ} {l : List ℕ},
    isStrictSorted (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hx => by simp at hx
  | a, b :: rest, h, x, hx => by
      simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact Nat.lt_trans h.1 (not_mem_of_lt_sorted h.2 x hx')

lemma nodup_of_isStrictSorted : ∀ {l : List ℕ}, isStrictSorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
      have hlt : ∀ x ∈ b :: rest, a < x := not_mem_of_lt_sorted h
      simp only [isStrictSorted, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl a (hlt a hmem),
        nodup_of_isStrictSorted h.2⟩

def pairLt (p q : ℕ × ℕ) : Bool :=
  p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)

def isStrictSortedPair : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => pairLt a b && isStrictSortedPair (b :: rest)

private lemma pairLt_trans {a b c : ℕ × ℕ} (h1 : pairLt a b = true) (h2 : pairLt b c = true) :
    pairLt a c = true := by
  simp only [pairLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨e1.trans e2, by omega⟩

private lemma pairLt_irrefl (a : ℕ × ℕ) : pairLt a a = false := by
  simp [pairLt]

private lemma lt_of_mem_sortedPair : ∀ {a : ℕ × ℕ} {l : List (ℕ × ℕ)},
    isStrictSortedPair (a :: l) = true → ∀ x ∈ l, pairLt a x = true
  | _, [], _, _, hx => by simp at hx
  | a, b :: rest, h, x, hx => by
      simp only [isStrictSortedPair, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact pairLt_trans h.1 (lt_of_mem_sortedPair h.2 x hx')

lemma nodup_of_isStrictSortedPair : ∀ {l : List (ℕ × ℕ)},
    isStrictSortedPair l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
      have hlt := lt_of_mem_sortedPair h
      simp only [isStrictSortedPair, Bool.and_eq_true] at h
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_isStrictSortedPair h.2⟩
      have hbad := hlt a hmem
      rw [pairLt_irrefl] at hbad
      exact Bool.noConfusion hbad

structure Vec7 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α

def Vec7.get {α : Type} (v : Vec7 α) (i : ℕ) : α :=
  match i with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | _ => v.v6

abbrev Grid3 := Vec7 (Vec7 (Vec7 (List ℕ)))

def Grid3.cell (g : Grid3) (d0 d1 d2 : ℕ) : List ℕ :=
  ((g.get d0).get d1).get d2

def Grid3.bucketOf (g : Grid3) (v : ℕ) : List ℕ :=
  g.cell (v % 7) ((v / 7) % 7) ((v / 49) % 7)

def gridComplete (g : Grid3) (L : List ℕ) : Bool :=
  L.all fun v => (g.bucketOf v).contains v

def Vec7.all {α : Type} (v : Vec7 α) (p : α → Bool) : Bool :=
  p v.v0 && p v.v1 && p v.v2 && p v.v3 && p v.v4 && p v.v5 && p v.v6

lemma Vec7.all_get {α : Type} {v : Vec7 α} {p : α → Bool} (h : v.all p = true) (i : ℕ) :
    p (v.get i) = true := by
  simp only [Vec7.all, Bool.and_eq_true] at h
  match i with
  | 0 => exact h.1.1.1.1.1.1
  | 1 => exact h.1.1.1.1.1.2
  | 2 => exact h.1.1.1.1.2
  | 3 => exact h.1.1.1.2
  | 4 => exact h.1.1.2
  | 5 => exact h.1.2
  | _ + 6 => exact h.2

def nbr3 (d : ℕ) : List ℕ := [(d + 6) % 7, d, (d + 1) % 7]

private lemma mem_nbr3_of_adjDig {x y : ℕ} (hx : x < 7) (hy : y < 7) (h : adjDig x y = true) :
    y ∈ nbr3 x := by
  simp only [adjDig, Bool.or_eq_true, beq_iff_eq] at h
  simp only [nbr3, List.mem_cons, List.not_mem_nil, or_false]
  omega

def gridAnyNbr (g : Grid3) (v : ℕ) (p : ℕ → Bool) : Bool :=
  let d0 := v % 7
  let d1 := (v / 7) % 7
  let d2 := (v / 49) % 7
  (nbr3 d0).any fun a =>
    let g1 := g.get a
    (nbr3 d1).any fun b =>
      let g2 := g1.get b
      (nbr3 d2).any fun c =>
        (g2.get c).any p

lemma gridAnyNbr_eq_true_of_mem {g : Grid3} {L : List ℕ} (hcomp : gridComplete g L = true)
    {v y : ℕ} (hy : y ∈ L) (hadj : adjNat5 v y = true) {p : ℕ → Bool} (hp : p y = true) :
    gridAnyNbr g v p = true := by
  have hmem : y ∈ g.bucketOf y := by
    have h1 := List.all_eq_true.mp hcomp y hy
    exact List.contains_iff_mem.mp h1
  simp only [adjNat5, Bool.and_eq_true] at hadj
  have ha : y % 7 ∈ nbr3 (v % 7) :=
    mem_nbr3_of_adjDig (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadj.1.1.1.1
  have hb : (y / 7) % 7 ∈ nbr3 ((v / 7) % 7) :=
    mem_nbr3_of_adjDig (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadj.1.1.1.2
  have hc : (y / 49) % 7 ∈ nbr3 ((v / 49) % 7) :=
    mem_nbr3_of_adjDig (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadj.1.1.2
  unfold gridAnyNbr
  rw [List.any_eq_true]
  refine ⟨y % 7, ha, ?_⟩
  rw [List.any_eq_true]
  refine ⟨(y / 7) % 7, hb, ?_⟩
  rw [List.any_eq_true]
  refine ⟨(y / 49) % 7, hc, ?_⟩
  rw [List.any_eq_true]
  exact ⟨y, hmem, hp⟩

def gridAdjList (g : Grid3) (v : ℕ) : List ℕ :=
  let d0 := v % 7
  let d1 := (v / 7) % 7
  let d2 := (v / 49) % 7
  (nbr3 d0).flatMap fun a =>
    let g1 := g.get a
    (nbr3 d1).flatMap fun b =>
      let g2 := g1.get b
      (nbr3 d2).flatMap fun c =>
        (g2.get c).filter fun y => adjNat5 v y

lemma mem_gridAdjList_of_mem {g : Grid3} {L : List ℕ} (hcomp : gridComplete g L = true)
    {v y : ℕ} (hy : y ∈ L) (hadj : adjNat5 v y = true) :
    y ∈ gridAdjList g v := by
  have hmem : y ∈ g.bucketOf y :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hcomp y hy)
  simp only [adjNat5, Bool.and_eq_true] at hadj
  have ha : y % 7 ∈ nbr3 (v % 7) :=
    mem_nbr3_of_adjDig (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadj.1.1.1.1
  have hb : (y / 7) % 7 ∈ nbr3 ((v / 7) % 7) :=
    mem_nbr3_of_adjDig (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadj.1.1.1.2
  have hc : (y / 49) % 7 ∈ nbr3 ((v / 49) % 7) :=
    mem_nbr3_of_adjDig (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadj.1.1.2
  unfold gridAdjList
  rw [List.mem_flatMap]
  refine ⟨y % 7, ha, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(y / 7) % 7, hb, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(y / 49) % 7, hc, ?_⟩
  rw [List.mem_filter]
  exact ⟨hmem, by simp only [adjNat5, Bool.and_eq_true]; exact hadj⟩

noncomputable def toFinset5 (L : List ℕ) : Finset V5 :=
  (L.map decode5).toFinset

lemma card_toFinset5_eq {L : List ℕ} (hnd : L.Nodup) (hlt : L.all (fun v => v < 16807) = true) :
    (toFinset5 L).card = L.length := by
  unfold toFinset5
  rw [List.toFinset_card_of_nodup, List.length_map]
  refine List.Nodup.map_on (fun a ha b hb heq => decode5_inj ?_ ?_ heq) hnd
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp hlt a ha)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp hlt b hb)

def checkIndepGrid (g : Grid3) (L : List ℕ) : Bool :=
  gridComplete g L &&
  L.all fun v => !(gridAnyNbr g v fun y => (y != v) && adjNat5 v y)

lemma indep1_of_checkIndepGrid {g : Grid3} {L : List ℕ}
    (hchk : checkIndepGrid g L = true) :
    IsIndep1 (toFinset5 L) := by
  simp only [checkIndepGrid, Bool.and_eq_true] at hchk
  intro u hu v hv hne hadj
  simp only [toFinset5, List.mem_toFinset, List.mem_map] at hu hv
  rcases hu with ⟨a, ha, rfl⟩
  rcases hv with ⟨b, hb, rfl⟩
  have hab_ne : a ≠ b := fun h => hne (by subst h; rfl)
  have hadjB : adjNat5 a b = true := (adjNat5_eq_true_iff a b).mpr hadj
  have hhit : gridAnyNbr g a (fun y => (y != a) && adjNat5 a y) = true :=
    gridAnyNbr_eq_true_of_mem hchk.1 hb hadjB (by simp [hab_ne.symm, hadjB])
  have hno := List.all_eq_true.mp hchk.2 a ha
  rw [hhit] at hno
  exact Bool.noConfusion hno

def checkSepGrid (gB : Grid3) (A B : List ℕ) : Bool :=
  gridComplete gB B &&
  A.all fun v => !(gridAnyNbr gB v fun y => adjNat5 v y)

lemma sep1_of_checkSepGrid {gB : Grid3} {A B : List ℕ} (hchk : checkSepGrid gB A B = true) :
    Sep1 (toFinset5 A) (toFinset5 B) := by
  simp only [checkSepGrid, Bool.and_eq_true] at hchk
  intro u hu v hv hadj
  simp only [toFinset5, List.mem_toFinset, List.mem_map] at hu hv
  rcases hu with ⟨a, ha, rfl⟩
  rcases hv with ⟨b, hb, rfl⟩
  have hadjB : adjNat5 a b = true := (adjNat5_eq_true_iff a b).mpr hadj
  have hhit : gridAnyNbr gB a (fun y => adjNat5 a y) = true :=
    gridAnyNbr_eq_true_of_mem hchk.1 hb hadjB hadjB
  have hno := List.all_eq_true.mp hchk.2 a ha
  rw [hhit] at hno
  exact Bool.noConfusion hno

def gridSound (g : Grid3) (L : List ℕ) : Bool :=
  g.all fun g1 => g1.all fun g2 => g2.all fun cell => cell.all fun y => L.contains y

lemma mem_of_gridAnyNbr {g : Grid3} {L : List ℕ} (hsnd : gridSound g L = true)
    {v : ℕ} {p : ℕ → Bool} (h : gridAnyNbr g v p = true) :
    ∃ y ∈ L, p y = true := by
  unfold gridAnyNbr at h
  rw [List.any_eq_true] at h; rcases h with ⟨a, _, h⟩
  rw [List.any_eq_true] at h; rcases h with ⟨b, _, h⟩
  rw [List.any_eq_true] at h; rcases h with ⟨c, _, h⟩
  rw [List.any_eq_true] at h; rcases h with ⟨y, hycell, hpy⟩
  have h1 := Vec7.all_get hsnd a
  have h2 := Vec7.all_get h1 b
  have h3 := Vec7.all_get h2 c
  have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp h3 y hycell)
  exact ⟨y, hmem, hpy⟩


def isoTV5 (u : V5) : V5 :=
  fun i => match i with
    | ⟨0, _⟩ => ⟨(9 - (u 1).val) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨1, _⟩ => u 3
    | ⟨2, _⟩ => u 0
    | ⟨3, _⟩ => ⟨(9 - (u 2).val) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨4, _⟩ => u 4

def isoStarV5 (u : V5) : V5 :=
  fun i => match i with
    | ⟨0, _⟩ => u 0
    | ⟨1, _⟩ => ⟨(9 - (u 2).val) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨2, _⟩ => u 4
    | ⟨3, _⟩ => u 1
    | ⟨4, _⟩ => ⟨(9 - (u 3).val) % 7, Nat.mod_lt _ (by omega)⟩

def isoTNat (v : ℕ) : ℕ :=
  let d0 := v % 7
  let d1 := (v / 7) % 7
  let d2 := (v / 49) % 7
  let d3 := (v / 343) % 7
  let d4 := (v / 2401) % 7
  ((9 - d1) % 7) + 7 * d3 + 49 * d0 + 343 * ((9 - d2) % 7) + 2401 * d4

def isoStarNat (v : ℕ) : ℕ :=
  let d0 := v % 7
  let d1 := (v / 7) % 7
  let d2 := (v / 49) % 7
  let d3 := (v / 343) % 7
  let d4 := (v / 2401) % 7
  d0 + 7 * ((9 - d2) % 7) + 49 * d4 + 343 * d1 + 2401 * ((9 - d3) % 7)

private lemma digit_pack {a b c d e : ℕ}
    (ha : a < 7) (hb : b < 7) (hc : c < 7) (hd : d < 7) (he : e < 7) :
    let n := a + 7 * b + 49 * c + 343 * d + 2401 * e
    n % 7 = a ∧ (n / 7) % 7 = b ∧ (n / 49) % 7 = c ∧ (n / 343) % 7 = d ∧ (n / 2401) % 7 = e := by
  omega

lemma decode5_isoTNat (v : ℕ) : decode5 (isoTNat v) = isoTV5 (decode5 v) := by
  have hp := digit_pack
    (Nat.mod_lt (9 - (v / 7) % 7) (by omega))
    (Nat.mod_lt (v / 343) (by omega))
    (Nat.mod_lt v (by omega))
    (Nat.mod_lt (9 - (v / 49) % 7) (by omega))
    (Nat.mod_lt (v / 2401) (by omega))
  ext i
  fin_cases i
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2.1
  · exact hp.2.2.2.2

lemma decode5_isoStarNat (v : ℕ) : decode5 (isoStarNat v) = isoStarV5 (decode5 v) := by
  have hp := digit_pack
    (Nat.mod_lt v (by omega))
    (Nat.mod_lt (9 - (v / 49) % 7) (by omega))
    (Nat.mod_lt (v / 2401) (by omega))
    (Nat.mod_lt (v / 7) (by omega))
    (Nat.mod_lt (9 - (v / 343) % 7) (by omega))
  ext i
  fin_cases i
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2.1
  · exact hp.2.2.2.2

private lemma adjC7_reflect (a b : Fin 7) (h : adjC7 a b) :
    adjC7 ⟨(9 - a.val) % 7, Nat.mod_lt _ (by omega)⟩
          ⟨(9 - b.val) % 7, Nat.mod_lt _ (by omega)⟩ := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · right; right; dsimp only; omega
  · right; left; dsimp only; omega

lemma adj5_isoTV5 {u v : V5} (h : adj5 u v) : adj5 (isoTV5 u) (isoTV5 v) := by
  intro i
  fin_cases i
  · exact adjC7_reflect (u 1) (v 1) (h 1)
  · exact h 3
  · exact h 0
  · exact adjC7_reflect (u 2) (v 2) (h 2)
  · exact h 4

lemma adj5_isoStarV5 {u v : V5} (h : adj5 u v) : adj5 (isoStarV5 u) (isoStarV5 v) := by
  intro i
  fin_cases i
  · exact h 0
  · exact adjC7_reflect (u 2) (v 2) (h 2)
  · exact h 4
  · exact h 1
  · exact adjC7_reflect (u 3) (v 3) (h 3)

private lemma reflect_inj {a b : Fin 7} (h : (9 - a.val) % 7 = (9 - b.val) % 7) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private lemma reflect_invol (a : Fin 7) : (9 - (9 - a.val) % 7) % 7 = a.val := by
  fin_cases a <;> decide

lemma isoTV5_inj : Function.Injective isoTV5 := by
  intro u v h
  have h0 : (9 - (u 1).val) % 7 = (9 - (v 1).val) % 7 := congrArg (fun f => (f 0).val) h
  have h1 : u 3 = v 3 := congrArg (fun f => f 1) h
  have h2 : u 0 = v 0 := congrArg (fun f => f 2) h
  have h3 : (9 - (u 2).val) % 7 = (9 - (v 2).val) % 7 := congrArg (fun f => (f 3).val) h
  have h4 : u 4 = v 4 := congrArg (fun f => f 4) h
  funext i
  fin_cases i
  · exact h2
  · exact reflect_inj h0
  · exact reflect_inj h3
  · exact h1
  · exact h4

lemma isoStarV5_inj : Function.Injective isoStarV5 := by
  intro u v h
  have h0 : u 0 = v 0 := congrArg (fun f => f 0) h
  have h1 : (9 - (u 2).val) % 7 = (9 - (v 2).val) % 7 := congrArg (fun f => (f 1).val) h
  have h2 : u 4 = v 4 := congrArg (fun f => f 2) h
  have h3 : u 1 = v 1 := congrArg (fun f => f 3) h
  have h4 : (9 - (u 3).val) % 7 = (9 - (v 3).val) % 7 := congrArg (fun f => (f 4).val) h
  funext i
  fin_cases i
  · exact h0
  · exact h3
  · exact reflect_inj h1
  · exact reflect_inj h4
  · exact h2

def isoTV5Inv (u : V5) : V5 :=
  fun i => match i with
    | ⟨0, _⟩ => u 2
    | ⟨1, _⟩ => ⟨(9 - (u 0).val) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨2, _⟩ => ⟨(9 - (u 3).val) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨3, _⟩ => u 1
    | ⟨4, _⟩ => u 4

def isoStarV5Inv (u : V5) : V5 :=
  fun i => match i with
    | ⟨0, _⟩ => u 0
    | ⟨1, _⟩ => u 3
    | ⟨2, _⟩ => ⟨(9 - (u 1).val) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨3, _⟩ => ⟨(9 - (u 4).val) % 7, Nat.mod_lt _ (by omega)⟩
    | ⟨4, _⟩ => u 2

lemma isoTV5_inv_left (u : V5) : isoTV5Inv (isoTV5 u) = u := by
  funext i
  fin_cases i
  · rfl
  · exact Fin.ext (reflect_invol (u 1))
  · exact Fin.ext (reflect_invol (u 2))
  · rfl
  · rfl

lemma isoStarV5_inv_left (u : V5) : isoStarV5Inv (isoStarV5 u) = u := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact Fin.ext (reflect_invol (u 2))
  · exact Fin.ext (reflect_invol (u 3))
  · rfl

lemma adj5_isoTV5_iff (u v : V5) : adj5 (isoTV5 u) (isoTV5 v) ↔ adj5 u v := by
  constructor
  · intro h i
    have hinv : adj5 (isoTV5Inv (isoTV5 u)) (isoTV5Inv (isoTV5 v)) := by
      intro j; fin_cases j
      · exact h 2
      · exact adjC7_reflect _ _ (h 0)
      · exact adjC7_reflect _ _ (h 3)
      · exact h 1
      · exact h 4
    rw [isoTV5_inv_left, isoTV5_inv_left] at hinv
    exact hinv i
  · exact adj5_isoTV5

lemma adj5_isoStarV5_iff (u v : V5) : adj5 (isoStarV5 u) (isoStarV5 v) ↔ adj5 u v := by
  constructor
  · intro h i
    have hinv : adj5 (isoStarV5Inv (isoStarV5 u)) (isoStarV5Inv (isoStarV5 v)) := by
      intro j; fin_cases j
      · exact h 0
      · exact h 3
      · exact adjC7_reflect _ _ (h 1)
      · exact adjC7_reflect _ _ (h 4)
      · exact h 2
    rw [isoStarV5_inv_left, isoStarV5_inv_left] at hinv
    exact hinv i
  · exact adj5_isoStarV5


lemma all_flatten_of_chunks {α : Type} {cs : List (List α)} {p : α → Bool}
    (h : cs.all (fun c => c.all p) = true) : cs.flatten.all p = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.flatten_cons, List.all_append, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

lemma mem_flatten_of_any_contains {α : Type} [BEq α] [LawfulBEq α]
    {cs : List (List α)} {v : α} (h : cs.any (fun c => c.contains v) = true) :
    v ∈ cs.flatten := by
  rw [List.any_eq_true] at h
  rcases h with ⟨c, hc, hv⟩
  exact List.mem_flatten.mpr ⟨c, hc, List.contains_iff_mem.mp hv⟩

lemma length_filter_flatten {α : Type} (p : α → Bool) (cs : List (List α)) :
    (cs.flatten.filter p).length = (cs.map fun c => (c.filter p).length).sum := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]

lemma gridComplete_flatten {g : Grid3} {cs : List (List ℕ)}
    (h : cs.all (fun c => gridComplete g c) = true) : gridComplete g cs.flatten = true :=
  all_flatten_of_chunks h

lemma checkIndepGrid_flatten {g : Grid3} {cs : List (List ℕ)}
    (h : cs.all (fun c => checkIndepGrid g c) = true) : checkIndepGrid g cs.flatten = true := by
  have h1 : cs.all (fun c => gridComplete g c) = true := by
    rw [List.all_eq_true] at h ⊢
    intro c hc
    have := h c hc
    simp only [checkIndepGrid, Bool.and_eq_true] at this
    exact this.1
  have h2 : cs.all (fun c => c.all fun v => !(gridAnyNbr g v fun y => (y != v) && adjNat5 v y)) = true := by
    rw [List.all_eq_true] at h ⊢
    intro c hc
    have := h c hc
    simp only [checkIndepGrid, Bool.and_eq_true] at this
    exact this.2
  simp only [checkIndepGrid, Bool.and_eq_true]
  exact ⟨all_flatten_of_chunks h1, all_flatten_of_chunks h2⟩

lemma checkSepGrid_flatten {gB : Grid3} {csA csB : List (List ℕ)}
    (hB : csB.all (fun c => gridComplete gB c) = true)
    (hA : csA.all (fun c => c.all fun v => !(gridAnyNbr gB v fun y => adjNat5 v y)) = true) :
    checkSepGrid gB csA.flatten csB.flatten = true := by
  simp only [checkSepGrid, Bool.and_eq_true]
  exact ⟨all_flatten_of_chunks hB, all_flatten_of_chunks hA⟩

lemma Vec7.all_mono {α : Type} {v : Vec7 α} {p q : α → Bool}
    (hp : v.all p = true) (himp : ∀ x, p x = true → q x = true) : v.all q = true := by
  simp only [Vec7.all, Bool.and_eq_true] at hp ⊢
  exact ⟨⟨⟨⟨⟨⟨himp _ hp.1.1.1.1.1.1, himp _ hp.1.1.1.1.1.2⟩, himp _ hp.1.1.1.1.2⟩,
    himp _ hp.1.1.1.2⟩, himp _ hp.1.1.2⟩, himp _ hp.1.2⟩, himp _ hp.2⟩

def gridSoundSlice (g1 : Vec7 (Vec7 (List ℕ))) (cs : List (List ℕ)) : Bool :=
  g1.all fun g2 => g2.all fun cell => cell.all fun y => cs.any fun c => c.contains y

def gridSoundChunks (g : Grid3) (cs : List (List ℕ)) : Bool :=
  g.all fun g1 => gridSoundSlice g1 cs

lemma gridSound_of_chunks {g : Grid3} {cs : List (List ℕ)} (h : gridSoundChunks g cs = true) :
    gridSound g cs.flatten = true := by
  refine Vec7.all_mono h fun g1 hg1 => ?_
  refine Vec7.all_mono hg1 fun g2 hg2 => ?_
  refine Vec7.all_mono hg2 fun cell hcell => ?_
  rw [List.all_eq_true] at hcell ⊢
  intro y hy
  exact List.contains_iff_mem.mpr (mem_flatten_of_any_contains (hcell y hy))

def checkChunksSortedNat (lo : ℕ) : List (List ℕ) → Bool
  | [] => true
  | c :: rest =>
      isStrictSorted c && c.all (fun y => lo ≤ y) &&
      match c.getLast? with
      | none => checkChunksSortedNat lo rest
      | some last => c.all (fun x => x ≤ last) && checkChunksSortedNat (last + 1) rest

private lemma nodup_and_ge_of_checkChunksSortedNat :
    ∀ (lo : ℕ) (cs : List (List ℕ)),
      checkChunksSortedNat lo cs = true →
      cs.flatten.Nodup ∧ ∀ y ∈ cs.flatten, lo ≤ y
  | _, [], _ => ⟨List.nodup_nil, by simp⟩
  | lo, c :: rest, h => by
      simp only [checkChunksSortedNat, Bool.and_eq_true] at h
      have hnd_c : c.Nodup := nodup_of_isStrictSorted h.1.1
      have hlo_c : ∀ y ∈ c, lo ≤ y := fun y hy =>
        decide_eq_true_eq.mp (List.all_eq_true.mp h.1.2 y hy)
      cases hlast : c.getLast? with
      | none =>
        have hc_nil : c = [] := List.getLast?_eq_none_iff.mp hlast
        subst hc_nil
        rw [hlast] at h
        exact nodup_and_ge_of_checkChunksSortedNat lo rest h.2
      | some last =>
        rw [hlast] at h
        simp only [Bool.and_eq_true] at h
        have hhi_c : ∀ x ∈ c, x ≤ last := fun x hx =>
          decide_eq_true_eq.mp (List.all_eq_true.mp h.2.1 x hx)
        have hlast_mem : last ∈ c := List.mem_of_getLast? hlast
        have hlo_last : lo ≤ last := hlo_c last hlast_mem
        have ih := nodup_and_ge_of_checkChunksSortedNat (last + 1) rest h.2.2
        refine ⟨?_, ?_⟩
        · rw [List.flatten_cons, List.nodup_append]
          refine ⟨hnd_c, ih.1, fun x hx y hy heq => ?_⟩
          have hx1 := hhi_c x hx
          have hy1 := ih.2 y hy
          omega
        · intro y hy
          rw [List.flatten_cons, List.mem_append] at hy
          rcases hy with hy | hy
          · exact hlo_c y hy
          · have hy1 := ih.2 y hy
            omega

lemma nodup_flatten_of_checkChunksSortedNat {cs : List (List ℕ)}
    (h : checkChunksSortedNat 0 cs = true) : cs.flatten.Nodup :=
  (nodup_and_ge_of_checkChunksSortedNat 0 cs h).1

def pairLe (p q : ℕ × ℕ) : Bool := (p == q) || pairLt p q

def checkChunksSortedPair (prev : Option (ℕ × ℕ)) : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | c :: rest =>
      isStrictSortedPair c &&
      (match prev with | none => true | some p => c.all (fun y => pairLt p y)) &&
      match c.getLast? with
      | none => checkChunksSortedPair prev rest
      | some last => c.all (fun x => pairLe x last) && checkChunksSortedPair (some last) rest

private lemma pairLt_of_pairLe_of_pairLt {a b c : ℕ × ℕ}
    (h1 : pairLe a b = true) (h2 : pairLt b c = true) : pairLt a c = true := by
  simp only [pairLe, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with rfl | h1
  · exact h2
  · exact pairLt_trans h1 h2

private lemma nodup_and_gt_of_checkChunksSortedPair :
    ∀ (prev : Option (ℕ × ℕ)) (cs : List (List (ℕ × ℕ))),
      checkChunksSortedPair prev cs = true →
      cs.flatten.Nodup ∧ ∀ p, prev = some p → ∀ y ∈ cs.flatten, pairLt p y = true
  | _, [], _ => ⟨List.nodup_nil, by simp⟩
  | prev, c :: rest, h => by
      simp only [checkChunksSortedPair, Bool.and_eq_true] at h
      have hnd_c : c.Nodup := nodup_of_isStrictSortedPair h.1.1
      have hprev_c : ∀ p, prev = some p → ∀ y ∈ c, pairLt p y = true := by
        intro p hp y hy
        have h2 := h.1.2
        rw [hp] at h2
        exact List.all_eq_true.mp h2 y hy
      cases hlast : c.getLast? with
      | none =>
        have hc_nil : c = [] := List.getLast?_eq_none_iff.mp hlast
        subst hc_nil
        rw [hlast] at h
        exact nodup_and_gt_of_checkChunksSortedPair prev rest h.2
      | some last =>
        rw [hlast] at h
        simp only [Bool.and_eq_true] at h
        have hhi_c : ∀ x ∈ c, pairLe x last = true := fun x hx =>
          List.all_eq_true.mp h.2.1 x hx
        have hlast_mem : last ∈ c := List.mem_of_getLast? hlast
        have ih := nodup_and_gt_of_checkChunksSortedPair (some last) rest h.2.2
        refine ⟨?_, ?_⟩
        · rw [List.flatten_cons, List.nodup_append]
          refine ⟨hnd_c, ih.1, fun x hx y hy heq => ?_⟩
          subst heq
          have hbad := pairLt_of_pairLe_of_pairLt (hhi_c x hx) (ih.2 last rfl x hy)
          rw [pairLt_irrefl] at hbad
          exact Bool.noConfusion hbad
        · intro p hp y hy
          rw [List.flatten_cons, List.mem_append] at hy
          rcases hy with hy | hy
          · exact hprev_c p hp y hy
          · exact pairLt_trans (hprev_c p hp last hlast_mem) (ih.2 last rfl y hy)

lemma nodup_flatten_of_checkChunksSortedPair {cs : List (List (ℕ × ℕ))}
    (h : checkChunksSortedPair none cs = true) : cs.flatten.Nodup :=
  (nodup_and_gt_of_checkChunksSortedPair none cs h).1

end ShannonC7C9aLB
