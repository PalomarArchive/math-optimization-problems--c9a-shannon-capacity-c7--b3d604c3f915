module

public import C9a.Exchange10DData

@[expose] public section

/-!
10-dimensional `S2a` substitution and exchange verification (size 134,753; safe subset 27,512).
Adapted from `ShannonBounds/Substitutions.lean` (`S2a`) in `spectra-research/shannon-capacity-lean`
(Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam, Apache-2.0, commit
`aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`) combined with Emirhan Inan's 272-pair exchange
data (`c7/exchanges.txt`, CC BY 4.0, `doi:10.5281/zenodo.24517880`); modified by G. Du (2026).
-/

namespace ShannonC7C9aLB

open scoped Classical

def pair2Equiv : (V5 × V5) ≃ (Fin 2 → V5) where
  toFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

lemma adjK_pair2_iff (p q : V5 × V5) :
    AdjK (pair2Equiv p) (pair2Equiv q) ↔ adj5 p.1 q.1 ∧ adj5 p.2 q.2 := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h1, h2⟩ i; fin_cases i <;> assumption

def decodePair2 (p : ℕ × ℕ) : Fin 2 → V5 :=
  pair2Equiv (decode5 p.1, decode5 p.2)

private lemma decodePair2_inj {p q : ℕ × ℕ}
    (hp : p.1 < 16807 ∧ p.2 < 16807) (hq : q.1 < 16807 ∧ q.2 < 16807)
    (h : decodePair2 p = decodePair2 q) : p = q := by
  have hpair := pair2Equiv.injective h
  have h1 := decode5_inj hp.1 hq.1 (congrArg Prod.fst hpair)
  have h2 := decode5_inj hp.2 hq.2 (congrArg Prod.snd hpair)
  exact Prod.ext h1 h2

def isSafe2 (f : Fin 2 → V5) : Prop :=
  ¬ ((f 0 ∈ evenSet5 ∧ f 1 ∈ evenSet5) ∨ (f 0 ∈ oddSet5 ∧ f 1 ∈ oddSet5))

private lemma mem_tReg_iff_inTReg (a : Fin 7) {v : ℕ} (hv : v < 16807) :
    decode5 v ∈ (reg5 ⟨a.val, by omega⟩).image isoTV5 ↔ inTReg a v = true := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨x, hx, hfx⟩
    simp only [reg5, toFinset5, List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨w, hw, rfl⟩
    have hlt_t : isoTNat w < 16807 := by
      dsimp only [isoTNat]
      have : (9 - (w / 7) % 7) % 7 < 7 := Nat.mod_lt _ (by omega)
      have : (w / 343) % 7 < 7 := Nat.mod_lt _ (by omega)
      have : w % 7 < 7 := Nat.mod_lt _ (by omega)
      have : (9 - (w / 49) % 7) % 7 < 7 := Nat.mod_lt _ (by omega)
      have : (w / 2401) % 7 < 7 := Nat.mod_lt _ (by omega)
      omega
    have heq : isoTNat w = v := decode5_inj hlt_t hv ((decode5_isoTNat w).trans hfx)
    subst heq
    have hmem : isoTNat w ∈ tRegList a := by
      rw [tRegList_eq_map]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
    exact List.all_eq_true.mp (tGrid_complete a) (isoTNat w) hmem
  · intro h
    have hmem_cell : v ∈ (tGrid7 a).bucketOf v := List.contains_iff_mem.mp h
    have h1 := Vec7.all_get (tGrid_sound a) (v % 7)
    have h2 := Vec7.all_get h1 ((v / 7) % 7)
    have h3 := Vec7.all_get h2 ((v / 49) % 7)
    have htmem : v ∈ tRegList a := List.contains_iff_mem.mp (List.all_eq_true.mp h3 v hmem_cell)
    rw [tRegList_eq_map] at htmem
    rcases List.mem_map.mp htmem with ⟨w, hw, rfl⟩
    rw [decode5_isoTNat]
    refine Finset.mem_image.mpr ⟨decode5 w, ?_, rfl⟩
    simp only [reg5, toFinset5, List.mem_toFinset, List.mem_map]
    exact ⟨w, hw, rfl⟩

private noncomputable def block2_raw (a b : Fin 7) : Finset (Fin 2 → V5) :=
  (((reg5 ⟨a.val, by omega⟩).image isoTV5) ×ˢ ((reg5 ⟨b.val, by omega⟩).image isoTV5)).map
    pair2Equiv.toEmbedding

private lemma block2_raw_indep (a b : Fin 7) : IsIndep5 2 (block2_raw a b) := by
  intro u hu v hv hne hadj
  rcases Finset.mem_map.mp hu with ⟨⟨x1, y1⟩, h1, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨⟨x2, y2⟩, h2, rfl⟩
  simp only [Equiv.coe_toEmbedding] at hadj
  rw [adjK_pair2_iff] at hadj
  rcases Finset.mem_product.mp h1 with ⟨hx1, hy1⟩
  rcases Finset.mem_product.mp h2 with ⟨hx2, hy2⟩
  rcases Finset.mem_image.mp hx1 with ⟨u1, hu1, rfl⟩
  rcases Finset.mem_image.mp hy1 with ⟨v1, hv1, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨u2, hu2, rfl⟩
  rcases Finset.mem_image.mp hy2 with ⟨v2, hv2, rfl⟩
  by_cases hu : u1 = u2
  · subst hu
    have hvne : v1 ≠ v2 := fun h => hne (by subst h; rfl)
    exact reg5_indep ⟨b.val, by omega⟩ v1 hv1 v2 hv2 hvne ((adj5_isoTV5_iff v1 v2).mp hadj.2)
  · exact reg5_indep ⟨a.val, by omega⟩ u1 hu1 u2 hu2 hu ((adj5_isoTV5_iff u1 u2).mp hadj.1)

private lemma block2_raw_sep {a1 b1 a2 b2 : Fin 7}
    (h : reqSep a1 a2 = true ∨ reqSep b1 b2 = true) :
    Sep5 2 (block2_raw a1 b1) (block2_raw a2 b2) := by
  have req2sep8 : ∀ x y : Fin 7, reqSep x y = true → sep8b ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = true := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp only [reqSep, sep8b] at hxy ⊢ <;> exact hxy
  intro u hu v hv hadj
  rcases Finset.mem_map.mp hu with ⟨⟨x1, y1⟩, h1, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨⟨x2, y2⟩, h2, rfl⟩
  simp only [Equiv.coe_toEmbedding] at hadj
  rw [adjK_pair2_iff] at hadj
  rcases Finset.mem_product.mp h1 with ⟨hx1, hy1⟩
  rcases Finset.mem_product.mp h2 with ⟨hx2, hy2⟩
  rcases Finset.mem_image.mp hx1 with ⟨u1, hu1, rfl⟩
  rcases Finset.mem_image.mp hy1 with ⟨v1, hv1, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨u2, hu2, rfl⟩
  rcases Finset.mem_image.mp hy2 with ⟨v2, hv2, rfl⟩
  rcases h with ha | hb
  · exact reg5_sep ⟨a1.val, by omega⟩ ⟨a2.val, by omega⟩ (req2sep8 _ _ ha)
      u1 hu1 u2 hu2 ((adj5_isoTV5_iff u1 u2).mp hadj.1)
  · exact reg5_sep ⟨b1.val, by omega⟩ ⟨b2.val, by omega⟩ (req2sep8 _ _ hb)
      v1 hv1 v2 hv2 ((adj5_isoTV5_iff v1 v2).mp hadj.2)

private lemma block2_raw_card (a b : Fin 7) : (block2_raw a b).card =
    ((regChunks8 ⟨a.val, by omega⟩).map List.length).sum *
    ((regChunks8 ⟨b.val, by omega⟩).map List.length).sum := by
  dsimp only [block2_raw]
  rw [Finset.card_map, Finset.card_product, Finset.card_image_of_injective _ isoTV5_inj,
      Finset.card_image_of_injective _ isoTV5_inj, reg5_card, reg5_card]

private lemma card_filter_block2_raw_safe (a b : Fin 7) :
    ((block2_raw a b).filter isSafe2).card =
      (tRegEOB a).1 * (tRegEOB b).1 -
      ((tRegEOB a).2.1 * (tRegEOB b).2.1 + (tRegEOB a).2.2.1 * (tRegEOB b).2.2.1 -
       (tRegEOB a).2.2.2 * (tRegEOB b).2.2.2) := by
  let A := (reg5 ⟨a.val, by omega⟩).image isoTV5
  let B := (reg5 ⟨b.val, by omega⟩).image isoTV5
  let Pbad : V5 × V5 → Prop := fun p =>
    (p.1 ∈ evenSet5 ∧ p.2 ∈ evenSet5) ∨ (p.1 ∈ oddSet5 ∧ p.2 ∈ oddSet5)
  let Sbad := (A ×ˢ B).filter Pbad
  let Ssafe := (A ×ˢ B).filter fun p => ¬ Pbad p
  have hEE : ((A ×ˢ B).filter fun p : V5 × V5 => p.1 ∈ evenSet5 ∧ p.2 ∈ evenSet5).card =
      (A.filter (· ∈ evenSet5)).card * (B.filter (· ∈ evenSet5)).card := by
    rw [← Finset.card_product]; congr 1; ext ⟨x, y⟩; simp [and_left_comm, and_assoc]
  have hOO : ((A ×ˢ B).filter fun p : V5 × V5 => p.1 ∈ oddSet5 ∧ p.2 ∈ oddSet5).card =
      (A.filter (· ∈ oddSet5)).card * (B.filter (· ∈ oddSet5)).card := by
    rw [← Finset.card_product]; congr 1; ext ⟨x, y⟩; simp [and_left_comm, and_assoc]
  have hBB : ((A ×ˢ B).filter fun p : V5 × V5 =>
        (p.1 ∈ evenSet5 ∧ p.2 ∈ evenSet5) ∧ (p.1 ∈ oddSet5 ∧ p.2 ∈ oddSet5)).card =
      (A.filter fun x => x ∈ evenSet5 ∧ x ∈ oddSet5).card *
      (B.filter fun y => y ∈ evenSet5 ∧ y ∈ oddSet5).card := by
    rw [← Finset.card_product]; congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨hx, hy⟩, ⟨hxe, hye⟩, ⟨hxo, hyo⟩⟩ => ⟨⟨hx, hxe, hxo⟩, ⟨hy, hye, hyo⟩⟩,
           fun ⟨⟨hx, hxe, hxo⟩, ⟨hy, hye, hyo⟩⟩ => ⟨⟨hx, hy⟩, ⟨hxe, hye⟩, ⟨hxo, hyo⟩⟩⟩
  have hbad : Sbad.card =
      (A.filter (· ∈ evenSet5)).card * (B.filter (· ∈ evenSet5)).card +
      (A.filter (· ∈ oddSet5)).card * (B.filter (· ∈ oddSet5)).card -
      (A.filter fun x => x ∈ evenSet5 ∧ x ∈ oddSet5).card *
      (B.filter fun y => y ∈ evenSet5 ∧ y ∈ oddSet5).card := by
    have hun : Sbad =
        ((A ×ˢ B).filter fun p : V5 × V5 => p.1 ∈ evenSet5 ∧ p.2 ∈ evenSet5) ∪
        ((A ×ˢ B).filter fun p : V5 × V5 => p.1 ∈ oddSet5 ∧ p.2 ∈ oddSet5) := by
      ext p; simp only [Sbad, Pbad, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hp, h⟩ => h.imp (fun h1 => ⟨hp, h1⟩) (fun h2 => ⟨hp, h2⟩),
             fun h => h.elim (fun ⟨hp, h1⟩ => ⟨hp, Or.inl h1⟩) (fun ⟨hp, h2⟩ => ⟨hp, Or.inr h2⟩)⟩
    have hinter : ((A ×ˢ B).filter fun p : V5 × V5 => p.1 ∈ evenSet5 ∧ p.2 ∈ evenSet5) ∩
        ((A ×ˢ B).filter fun p : V5 × V5 => p.1 ∈ oddSet5 ∧ p.2 ∈ oddSet5) =
        ((A ×ˢ B).filter fun p : V5 × V5 =>
          (p.1 ∈ evenSet5 ∧ p.2 ∈ evenSet5) ∧ (p.1 ∈ oddSet5 ∧ p.2 ∈ oddSet5)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨hp, h1⟩, ⟨hp, h2⟩⟩⟩
    have hcu := Finset.card_union_add_card_inter
      ((A ×ˢ B).filter fun p : V5 × V5 => p.1 ∈ evenSet5 ∧ p.2 ∈ evenSet5)
      ((A ×ˢ B).filter fun p : V5 × V5 => p.1 ∈ oddSet5 ∧ p.2 ∈ oddSet5)
    rw [← hun, hinter, hEE, hOO, hBB] at hcu
    omega
  have hcompl : Ssafe.card + Sbad.card = (A ×ˢ B).card := by
    have hun : Ssafe ∪ Sbad = A ×ˢ B := by
      ext p; simp only [Ssafe, Sbad, Finset.mem_union, Finset.mem_filter]
      constructor
      · exact fun h => h.elim And.left And.left
      · intro hp; by_cases h : Pbad p
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    have hdj : Disjoint Ssafe Sbad := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [Ssafe, Sbad, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdj, hun]
  have hmap : ((block2_raw a b).filter isSafe2).card = Ssafe.card := by
    dsimp only [block2_raw, Ssafe, Pbad, A, B]
    rw [Finset.filter_map, Finset.card_map]
    exact congrArg Finset.card (Finset.filter_congr fun ⟨x, y⟩ _ => Iff.rfl)
  have hcnt : ∀ c : Fin 7,
      let C := (reg5 ⟨c.val, by omega⟩).image isoTV5
      C.card = (tRegEOB c).1 ∧
      (C.filter (· ∈ evenSet5)).card = (tRegEOB c).2.1 ∧
      (C.filter (· ∈ oddSet5)).card = (tRegEOB c).2.2.1 ∧
      (C.filter fun x => x ∈ evenSet5 ∧ x ∈ oddSet5).card = (tRegEOB c).2.2.2 := by
    intro c
    have hnd := regList8_nodup ⟨c.val, by omega⟩
    have hlt := regList8_lt ⟨c.val, by omega⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [tRegEOB]; rw [Finset.card_image_of_injective _ isoTV5_inj, reg5_card]
    · dsimp only [reg5, regList8, tRegEOB]
      exact card_filter_toFinset5_image isoTNat isoTV5 decode5_isoTNat isoTV5_inj
        (· ∈ evenSet5) inEvenGrid mem_evenSet5_iff_grid _ hnd hlt
    · dsimp only [reg5, regList8, tRegEOB]
      exact card_filter_toFinset5_image isoTNat isoTV5 decode5_isoTNat isoTV5_inj
        (· ∈ oddSet5) inOddGrid mem_oddSet5_iff_grid _ hnd hlt
    · dsimp only [reg5, regList8, tRegEOB]
      exact card_filter_toFinset5_image isoTNat isoTV5 decode5_isoTNat isoTV5_inj
        (fun x => x ∈ evenSet5 ∧ x ∈ oddSet5) (fun v => inEvenGrid v && inOddGrid v)
        (fun v => by simp [mem_evenSet5_iff_grid, mem_oddSet5_iff_grid]) _ hnd hlt
  have ha := hcnt a
  have hb := hcnt b
  rw [Finset.card_product, hbad] at hcompl
  rw [hmap]
  dsimp only [A, B] at hcompl
  rw [ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2.1, hb.2.2.1, ha.2.2.2, hb.2.2.2] at hcompl
  exact Nat.eq_sub_of_add_eq hcompl

private lemma mem_block2_raw_iff (a b : Fin 7) {p : ℕ × ℕ} (hp : p.1 < 16807 ∧ p.2 < 16807) :
    decodePair2 p ∈ block2_raw a b ↔ inTReg a p.1 = true ∧ inTReg b p.2 = true := by
  dsimp only [block2_raw, decodePair2]
  rw [Finset.mem_map_equiv]
  simp only [Equiv.symm_apply_apply, Finset.mem_product, mem_tReg_iff_inTReg a hp.1,
    mem_tReg_iff_inTReg b hp.2]

private lemma mem_block2_raw_exists (a b : Fin 7) {v : Fin 2 → V5} (hv : v ∈ block2_raw a b) :
    ∃ x y : ℕ, inTReg a x = true ∧ inTReg b y = true ∧ v = decodePair2 (x, y) := by
  rcases Finset.mem_map.mp hv with ⟨⟨x, y⟩, hxy, rfl⟩
  rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
  rcases Finset.mem_image.mp hx with ⟨u1, hu1, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨v1, hv1, rfl⟩
  simp only [reg5, toFinset5, List.mem_toFinset, List.mem_map] at hu1 hv1
  rcases hu1 with ⟨w1, hw1, rfl⟩
  rcases hv1 with ⟨w2, hw2, rfl⟩
  have hx1 : isoTNat w1 ∈ tRegList a := by rw [tRegList_eq_map]; exact List.mem_map.mpr ⟨w1, hw1, rfl⟩
  have hy1 : isoTNat w2 ∈ tRegList b := by rw [tRegList_eq_map]; exact List.mem_map.mpr ⟨w2, hw2, rfl⟩
  exact ⟨isoTNat w1, isoTNat w2,
    List.all_eq_true.mp (tGrid_complete a) _ hx1,
    List.all_eq_true.mp (tGrid_complete b) _ hy1,
    by simp only [Equiv.coe_toEmbedding, decodePair2, decode5_isoTNat]⟩

lemma block2_exists : ∃ B : Fin 7 → Fin 7 → Finset (Fin 2 → V5),
    (∀ a b, IsIndep5 2 (B a b)) ∧
    (∀ a1 b1 a2 b2, (reqSep a1 a2 = true ∨ reqSep b1 b2 = true) → Sep5 2 (B a1 b1) (B a2 b2)) ∧
    (∀ a b, (B a b).card = ((regChunks8 ⟨a.val, by omega⟩).map List.length).sum *
        ((regChunks8 ⟨b.val, by omega⟩).map List.length).sum) ∧
    (∀ a b, ((B a b).filter isSafe2).card =
        (tRegEOB a).1 * (tRegEOB b).1 -
        ((tRegEOB a).2.1 * (tRegEOB b).2.1 + (tRegEOB a).2.2.1 * (tRegEOB b).2.2.1 -
         (tRegEOB a).2.2.2 * (tRegEOB b).2.2.2)) ∧
    (∀ a b (p : ℕ × ℕ), p.1 < 16807 ∧ p.2 < 16807 →
        (decodePair2 p ∈ B a b ↔ inTReg a p.1 = true ∧ inTReg b p.2 = true)) ∧
    (∀ a b v, v ∈ B a b → ∃ x y : ℕ, inTReg a x = true ∧ inTReg b y = true ∧ v = decodePair2 (x, y)) :=
  ⟨block2_raw, block2_raw_indep, fun _ _ _ _ h => block2_raw_sep h, block2_raw_card,
    card_filter_block2_raw_safe, fun a b _ hp => mem_block2_raw_iff a b hp,
    fun a b _ hv => mem_block2_raw_exists a b hv⟩

noncomputable def block2 : Fin 7 → Fin 7 → Finset (Fin 2 → V5) := Classical.choose block2_exists

private lemma block2_indep (a b : Fin 7) : IsIndep5 2 (block2 a b) :=
  (Classical.choose_spec block2_exists).1 a b

private lemma block2_sep {a1 b1 a2 b2 : Fin 7}
    (h : reqSep a1 a2 = true ∨ reqSep b1 b2 = true) :
    Sep5 2 (block2 a1 b1) (block2 a2 b2) :=
  (Classical.choose_spec block2_exists).2.1 a1 b1 a2 b2 h

private lemma block2_card (a b : Fin 7) : (block2 a b).card =
    ((regChunks8 ⟨a.val, by omega⟩).map List.length).sum *
    ((regChunks8 ⟨b.val, by omega⟩).map List.length).sum :=
  (Classical.choose_spec block2_exists).2.2.1 a b

private lemma card_filter_block2_safe (a b : Fin 7) :
    ((block2 a b).filter isSafe2).card =
      (tRegEOB a).1 * (tRegEOB b).1 -
      ((tRegEOB a).2.1 * (tRegEOB b).2.1 + (tRegEOB a).2.2.1 * (tRegEOB b).2.2.1 -
       (tRegEOB a).2.2.2 * (tRegEOB b).2.2.2) :=
  (Classical.choose_spec block2_exists).2.2.2.1 a b

private lemma mem_block2_iff (a b : Fin 7) {p : ℕ × ℕ} (hp : p.1 < 16807 ∧ p.2 < 16807) :
    decodePair2 p ∈ block2 a b ↔ inTReg a p.1 = true ∧ inTReg b p.2 = true :=
  (Classical.choose_spec block2_exists).2.2.2.2.1 a b p hp

private lemma mem_block2_exists {a b : Fin 7} {v : Fin 2 → V5} (hv : v ∈ block2 a b) :
    ∃ x y : ℕ, inTReg a x = true ∧ inTReg b y = true ∧ v = decodePair2 (x, y) :=
  (Classical.choose_spec block2_exists).2.2.2.2.2 a b v hv

private noncomputable def S0_10D_raw : Finset (Fin 2 → V5) :=
  (((((block2 0 0 ∪ block2 5 3) ∪ block2 6 2) ∪ block2 3 6) ∪ block2 2 5) ∪ block2 4 1) ∪ block2 1 4

private lemma S0_10D_raw_indep_and_card : IsIndep5 2 S0_10D_raw ∧ S0_10D_raw.card = 134753 := by
  have bcard := block2_card
  have s01 : Sep5 2 (block2 0 0) (block2 5 3) := block2_sep (Or.inl rfl)
  have s02 : Sep5 2 (block2 0 0) (block2 6 2) := block2_sep (Or.inl rfl)
  have s03 : Sep5 2 (block2 0 0) (block2 3 6) := block2_sep (Or.inr rfl)
  have s04 : Sep5 2 (block2 0 0) (block2 2 5) := block2_sep (Or.inr rfl)
  have s05 : Sep5 2 (block2 0 0) (block2 4 1) := block2_sep (Or.inl rfl)
  have s06 : Sep5 2 (block2 0 0) (block2 1 4) := block2_sep (Or.inr rfl)
  have s12 : Sep5 2 (block2 5 3) (block2 6 2) := block2_sep (Or.inr rfl)
  have s13 : Sep5 2 (block2 5 3) (block2 3 6) := block2_sep (Or.inr rfl)
  have s14 : Sep5 2 (block2 5 3) (block2 2 5) := block2_sep (Or.inl rfl)
  have s15 : Sep5 2 (block2 5 3) (block2 4 1) := block2_sep (Or.inr rfl)
  have s16 : Sep5 2 (block2 5 3) (block2 1 4) := block2_sep (Or.inl rfl)
  have s23 : Sep5 2 (block2 6 2) (block2 3 6) := block2_sep (Or.inl rfl)
  have s24 : Sep5 2 (block2 6 2) (block2 2 5) := block2_sep (Or.inr rfl)
  have s25 : Sep5 2 (block2 6 2) (block2 4 1) := block2_sep (Or.inr rfl)
  have s26 : Sep5 2 (block2 6 2) (block2 1 4) := block2_sep (Or.inl rfl)
  have s34 : Sep5 2 (block2 3 6) (block2 2 5) := block2_sep (Or.inl rfl)
  have s35 : Sep5 2 (block2 3 6) (block2 4 1) := block2_sep (Or.inr rfl)
  have s36 : Sep5 2 (block2 3 6) (block2 1 4) := block2_sep (Or.inl rfl)
  have s45 : Sep5 2 (block2 2 5) (block2 4 1) := block2_sep (Or.inr rfl)
  have s46 : Sep5 2 (block2 2 5) (block2 1 4) := block2_sep (Or.inl rfl)
  have s56 : Sep5 2 (block2 4 1) (block2 1 4) := block2_sep (Or.inl rfl)
  have hU1 := (block2_indep 0 0).union (block2_indep 5 3) s01
  have hS2 := s02.union_left s12
  have hU2 := hU1.union (block2_indep 6 2) hS2
  have hS3 := (s03.union_left s13).union_left s23
  have hU3 := hU2.union (block2_indep 3 6) hS3
  have hS4 := ((s04.union_left s14).union_left s24).union_left s34
  have hU4 := hU3.union (block2_indep 2 5) hS4
  have hS5 := (((s05.union_left s15).union_left s25).union_left s35).union_left s45
  have hU5 := hU4.union (block2_indep 4 1) hS5
  have hS6 := ((((s06.union_left s16).union_left s26).union_left s36).union_left s46).union_left s56
  refine ⟨hU5.union (block2_indep 1 4) hS6, ?_⟩
  dsimp only [S0_10D_raw]
  rw [card_union_of_sep5 hS6, card_union_of_sep5 hS5, card_union_of_sep5 hS4,
      card_union_of_sep5 hS3, card_union_of_sep5 hS2, card_union_of_sep5 s01,
      bcard, bcard, bcard, bcard, bcard, bcard, bcard]
  decide

lemma safeFromEven_of_isSafe2 {f : Fin 2 → V5} (h : isSafe2 f) :
    SafeFromEven evenSet5 oddSet5 2 f := by
  by_cases h0 : f 0 ∉ evenSet5 ∧ f 0 ∉ oddSet5
  · exact Or.inl ⟨0, h0⟩
  · by_cases h1 : f 1 ∉ evenSet5 ∧ f 1 ∉ oddSet5
    · exact Or.inl ⟨1, h1⟩
    · right
      have h0EO : f 0 ∈ evenSet5 ∨ f 0 ∈ oddSet5 := by
        by_cases hE : f 0 ∈ evenSet5
        · exact Or.inl hE
        · exact Or.inr (Classical.byContradiction fun hO => h0 ⟨hE, hO⟩)
      have h1EO : f 1 ∈ evenSet5 ∨ f 1 ∈ oddSet5 := by
        by_cases hE : f 1 ∈ evenSet5
        · exact Or.inl hE
        · exact Or.inr (Classical.byContradiction fun hO => h1 ⟨hE, hO⟩)
      have hpure : ∀ i : Fin 2, (f i ∈ evenSet5 ∧ f i ∉ oddSet5) ∨ (f i ∉ evenSet5 ∧ f i ∈ oddSet5) := by
        intro i; fin_cases i
        · by_cases hE : f 0 ∈ evenSet5
          · left; refine ⟨hE, fun hO => h ?_⟩
            rcases h1EO with h1E | h1O
            · exact Or.inl ⟨hE, h1E⟩
            · exact Or.inr ⟨hO, h1O⟩
          · right; exact ⟨hE, h0EO.resolve_left hE⟩
        · by_cases hE : f 1 ∈ evenSet5
          · left; refine ⟨hE, fun hO => h ?_⟩
            rcases h0EO with h0E | h0O
            · exact Or.inl ⟨h0E, hE⟩
            · exact Or.inr ⟨h0O, hO⟩
          · right; exact ⟨hE, h1EO.resolve_left hE⟩
      refine ⟨hpure, ?_⟩
      rcases hpure 0 with ⟨h0E, h0nO⟩ | ⟨h0nE, h0O⟩
      · have h1O : f 1 ∈ oddSet5 := by
          rcases hpure 1 with ⟨h1E, _⟩ | ⟨_, h1O⟩
          · exact absurd (Or.inl ⟨h0E, h1E⟩) h
          · exact h1O
        have hfilt : (Finset.univ.filter fun i : Fin 2 => f i ∈ oddSet5) = {1} := by
          ext i; fin_cases i <;> simp [h0nO, h1O]
        rw [hfilt]; simp
      · have h1nO : f 1 ∉ oddSet5 := fun h1O => h (Or.inr ⟨h0O, h1O⟩)
        have hfilt : (Finset.univ.filter fun i : Fin 2 => f i ∈ oddSet5) = {0} := by
          ext i; fin_cases i <;> simp [h0O, h1nO]
        rw [hfilt]; simp

private lemma S0_10D_raw_safe_card : (S0_10D_raw.filter isSafe2).card = 27480 := by
  have disjf : ∀ {X Y : Finset (Fin 2 → V5)}, Sep5 2 X Y →
      Disjoint (X.filter isSafe2) (Y.filter isSafe2) :=
    fun h => h.disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have s01 : Sep5 2 (block2 0 0) (block2 5 3) := block2_sep (Or.inl rfl)
  have s02 : Sep5 2 (block2 0 0) (block2 6 2) := block2_sep (Or.inl rfl)
  have s03 : Sep5 2 (block2 0 0) (block2 3 6) := block2_sep (Or.inr rfl)
  have s04 : Sep5 2 (block2 0 0) (block2 2 5) := block2_sep (Or.inr rfl)
  have s05 : Sep5 2 (block2 0 0) (block2 4 1) := block2_sep (Or.inl rfl)
  have s06 : Sep5 2 (block2 0 0) (block2 1 4) := block2_sep (Or.inr rfl)
  have s12 : Sep5 2 (block2 5 3) (block2 6 2) := block2_sep (Or.inr rfl)
  have s13 : Sep5 2 (block2 5 3) (block2 3 6) := block2_sep (Or.inr rfl)
  have s14 : Sep5 2 (block2 5 3) (block2 2 5) := block2_sep (Or.inl rfl)
  have s15 : Sep5 2 (block2 5 3) (block2 4 1) := block2_sep (Or.inr rfl)
  have s16 : Sep5 2 (block2 5 3) (block2 1 4) := block2_sep (Or.inl rfl)
  have s23 : Sep5 2 (block2 6 2) (block2 3 6) := block2_sep (Or.inl rfl)
  have s24 : Sep5 2 (block2 6 2) (block2 2 5) := block2_sep (Or.inr rfl)
  have s25 : Sep5 2 (block2 6 2) (block2 4 1) := block2_sep (Or.inr rfl)
  have s26 : Sep5 2 (block2 6 2) (block2 1 4) := block2_sep (Or.inl rfl)
  have s34 : Sep5 2 (block2 3 6) (block2 2 5) := block2_sep (Or.inl rfl)
  have s35 : Sep5 2 (block2 3 6) (block2 4 1) := block2_sep (Or.inr rfl)
  have s36 : Sep5 2 (block2 3 6) (block2 1 4) := block2_sep (Or.inl rfl)
  have s45 : Sep5 2 (block2 2 5) (block2 4 1) := block2_sep (Or.inr rfl)
  have s46 : Sep5 2 (block2 2 5) (block2 1 4) := block2_sep (Or.inl rfl)
  have s56 : Sep5 2 (block2 4 1) (block2 1 4) := block2_sep (Or.inl rfl)
  have hS2 := s02.union_left s12
  have hS3 := (s03.union_left s13).union_left s23
  have hS4 := ((s04.union_left s14).union_left s24).union_left s34
  have hS5 := (((s05.union_left s15).union_left s25).union_left s35).union_left s45
  have hS6 := ((((s06.union_left s16).union_left s26).union_left s36).union_left s46).union_left s56
  dsimp only [S0_10D_raw]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (disjf hS6),
      Finset.filter_union, Finset.card_union_of_disjoint (disjf hS5),
      Finset.filter_union, Finset.card_union_of_disjoint (disjf hS4),
      Finset.filter_union, Finset.card_union_of_disjoint (disjf hS3),
      Finset.filter_union, Finset.card_union_of_disjoint (disjf hS2),
      Finset.filter_union, Finset.card_union_of_disjoint (disjf s01),
      card_filter_block2_safe, card_filter_block2_safe, card_filter_block2_safe,
      card_filter_block2_safe, card_filter_block2_safe, card_filter_block2_safe,
      card_filter_block2_safe]
  rcases tRegEOB_vals with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  rw [h0, h1, h2, h3, h4, h5, h6]
  decide

noncomputable def toFinsetPairs (cs : List (List (ℕ × ℕ))) : Finset (Fin 2 → V5) :=
  cs.foldr (fun c acc => (c.map decodePair2).toFinset ∪ acc) ∅

private lemma mem_toFinsetPairs {cs : List (List (ℕ × ℕ))} {x : Fin 2 → V5} :
    x ∈ toFinsetPairs cs ↔ ∃ p ∈ cs.flatten, decodePair2 p = x := by
  induction cs with
  | nil => simp [toFinsetPairs]
  | cons c rest ih =>
    change x ∈ (c.map decodePair2).toFinset ∪ toFinsetPairs rest ↔ _
    rw [Finset.mem_union, List.mem_toFinset, List.mem_map, ih, List.flatten_cons]
    simp only [List.mem_append]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, Or.inl hp, rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    · rintro ⟨p, hp | hp, rfl⟩
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨p, hp, rfl⟩

private lemma toFinsetPairs_eq_flatten (cs : List (List (ℕ × ℕ))) :
    toFinsetPairs cs = (cs.flatten.map decodePair2).toFinset := by
  ext x
  rw [mem_toFinsetPairs, List.mem_toFinset, List.mem_map]

private lemma mem_S0_raw_iff_inS0Bool {p : ℕ × ℕ} (hp : p.1 < 16807 ∧ p.2 < 16807) :
    decodePair2 p ∈ S0_10D_raw ↔ inS0Bool p = true := by
  dsimp only [S0_10D_raw, inS0Bool, s2boPairs]
  simp only [Finset.mem_union, mem_block2_iff _ _ hp, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, or_assoc]

private lemma mem_tRegList_of_inTReg {a : Fin 7} {v : ℕ} (h : inTReg a v = true) :
    v ∈ tRegList a := by
  have hmem_cell : v ∈ (tGrid7 a).bucketOf v := List.contains_iff_mem.mp h
  have h1 := Vec7.all_get (tGrid_sound a) (v % 7)
  have h2 := Vec7.all_get h1 ((v / 7) % 7)
  have h3 := Vec7.all_get h2 ((v / 49) % 7)
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h3 v hmem_cell)

private lemma mem_S0_raw_blocks {v : Fin 2 → V5} (hvS0 : v ∈ S0_10D_raw) :
    ∃ ab ∈ s2boPairs, ∃ x y : ℕ, inTReg ab.1 x = true ∧ inTReg ab.2 y = true ∧
      v = decodePair2 (x, y) := by
  dsimp only [S0_10D_raw] at hvS0
  simp only [Finset.mem_union] at hvS0
  rcases hvS0 with (((((h | h) | h) | h) | h) | h) | h
  · rcases mem_block2_exists h with ⟨x, y, hx, hy, hv⟩; exact ⟨(0, 0), by decide, x, y, hx, hy, hv⟩
  · rcases mem_block2_exists h with ⟨x, y, hx, hy, hv⟩; exact ⟨(5, 3), by decide, x, y, hx, hy, hv⟩
  · rcases mem_block2_exists h with ⟨x, y, hx, hy, hv⟩; exact ⟨(6, 2), by decide, x, y, hx, hy, hv⟩
  · rcases mem_block2_exists h with ⟨x, y, hx, hy, hv⟩; exact ⟨(3, 6), by decide, x, y, hx, hy, hv⟩
  · rcases mem_block2_exists h with ⟨x, y, hx, hy, hv⟩; exact ⟨(2, 5), by decide, x, y, hx, hy, hv⟩
  · rcases mem_block2_exists h with ⟨x, y, hx, hy, hv⟩; exact ⟨(4, 1), by decide, x, y, hx, hy, hv⟩
  · rcases mem_block2_exists h with ⟨x, y, hx, hy, hv⟩; exact ⟨(1, 4), by decide, x, y, hx, hy, hv⟩

private lemma card_pair_list_and_safe (L : List (ℕ × ℕ)) (hnd : L.Nodup)
    (hlt : L.all (fun p => p.1 < 16807 && p.2 < 16807) = true) :
    (L.map decodePair2).toFinset.card = L.length ∧
    ((L.map decodePair2).toFinset.filter isSafe2).card = (L.filter isSafe2Nat).length := by
  have hinj : ∀ a ∈ L, ∀ b ∈ L, decodePair2 a = decodePair2 b → a = b := by
    intro a ha b hb heq
    have hla := List.all_eq_true.mp hlt a ha
    have hlb := List.all_eq_true.mp hlt b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hla hlb
    exact decodePair2_inj hla hlb heq
  have hc : (L.map decodePair2).toFinset.card = L.length := by
    rw [List.toFinset_card_of_nodup (hnd.map_on hinj), List.length_map]
  have hf : (L.map decodePair2).toFinset.filter isSafe2 = ((L.filter isSafe2Nat).map decodePair2).toFinset := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hs⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      simp only [isSafe2, decodePair2, pair2Equiv, Equiv.coe_fn_mk, mem_evenSet5_iff_grid,
        mem_oddSet5_iff_grid] at hs
      unfold isSafe2Nat
      cases h1 : inEvenGrid p.1 <;> cases h2 : inEvenGrid p.2 <;>
        cases h3 : inOddGrid p.1 <;> cases h4 : inOddGrid p.2 <;> simp_all
    · rintro ⟨p, ⟨hp, hs⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      simp only [isSafe2, decodePair2, pair2Equiv, Equiv.coe_fn_mk, mem_evenSet5_iff_grid,
        mem_oddSet5_iff_grid]
      unfold isSafe2Nat at hs
      cases h1 : inEvenGrid p.1 <;> cases h2 : inEvenGrid p.2 <;>
        cases h3 : inOddGrid p.1 <;> cases h4 : inOddGrid p.2 <;> simp_all
  refine ⟨hc, ?_⟩
  rw [hf, List.toFinset_card_of_nodup ((hnd.filter _).map_on fun a ha b hb =>
    hinj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1), List.length_map]

lemma S0_10D_exists : ∃ S : Finset (Fin 2 → V5),
    IsIndep5 2 S ∧ S.card = 134753 ∧ (S.filter isSafe2).card = 27480 ∧
    (∀ p : ℕ × ℕ, p.1 < 16807 ∧ p.2 < 16807 → (decodePair2 p ∈ S ↔ inS0Bool p = true)) ∧
    (∀ v ∈ S, ∃ ab ∈ s2boPairs, ∃ x y : ℕ, inTReg ab.1 x = true ∧ inTReg ab.2 y = true ∧
      v = decodePair2 (x, y)) := by
  refine ⟨S0_10D_raw, S0_10D_raw_indep_and_card.1, S0_10D_raw_indep_and_card.2,
    S0_10D_raw_safe_card, ?_, ?_⟩
  · intro p hp; exact mem_S0_raw_iff_inS0Bool hp
  · intro v hv; exact mem_S0_raw_blocks hv

noncomputable def S0_10D : Finset (Fin 2 → V5) := Classical.choose S0_10D_exists

lemma S0_10D_indep_and_card : IsIndep5 2 S0_10D ∧ S0_10D.card = 134753 :=
  ⟨(Classical.choose_spec S0_10D_exists).1, (Classical.choose_spec S0_10D_exists).2.1⟩

private lemma S0_10D_safe_card : (S0_10D.filter isSafe2).card = 27480 :=
  (Classical.choose_spec S0_10D_exists).2.2.1

private lemma mem_S0_iff_inS0Bool {p : ℕ × ℕ} (hp : p.1 < 16807 ∧ p.2 < 16807) :
    decodePair2 p ∈ S0_10D ↔ inS0Bool p = true :=
  (Classical.choose_spec S0_10D_exists).2.2.2.1 p hp

private lemma mem_S0_blocks {v : Fin 2 → V5} (hv : v ∈ S0_10D) :
    ∃ ab ∈ s2boPairs, ∃ x y : ℕ, inTReg ab.1 x = true ∧ inTReg ab.2 y = true ∧
      v = decodePair2 (x, y) :=
  (Classical.choose_spec S0_10D_exists).2.2.2.2 v hv

lemma dropFinset_exists : ∃ D : Finset (Fin 2 → V5),
    (∀ x, x ∈ D ↔ ∃ p ∈ dropChunks.flatten, decodePair2 p = x) ∧
    D.card = 272 ∧ (D.filter isSafe2).card = 120 := by
  refine ⟨toFinsetPairs dropChunks, fun _ => mem_toFinsetPairs, ?_, ?_⟩
  · rw [toFinsetPairs_eq_flatten]
    exact (card_pair_list_and_safe dropList drop_nodup drop_lt).1.trans drop_len_safe.1
  · rw [toFinsetPairs_eq_flatten]
    exact (card_pair_list_and_safe dropList drop_nodup drop_lt).2.trans drop_len_safe.2

noncomputable def dropFinset : Finset (Fin 2 → V5) := Classical.choose dropFinset_exists

private lemma mem_dropFinset {x : Fin 2 → V5} :
    x ∈ dropFinset ↔ ∃ p ∈ dropChunks.flatten, decodePair2 p = x :=
  (Classical.choose_spec dropFinset_exists).1 x

private lemma dropFinset_cards : dropFinset.card = 272 ∧ (dropFinset.filter isSafe2).card = 120 :=
  (Classical.choose_spec dropFinset_exists).2

lemma addFinset_exists : ∃ A : Finset (Fin 2 → V5),
    (∀ x, x ∈ A ↔ ∃ p ∈ addChunks.flatten, decodePair2 p = x) ∧
    A.card = 272 ∧ (A.filter isSafe2).card = 152 := by
  refine ⟨toFinsetPairs addChunks, fun _ => mem_toFinsetPairs, ?_, ?_⟩
  · rw [toFinsetPairs_eq_flatten]
    exact (card_pair_list_and_safe addList add_nodup add_lt).1.trans add_len_safe.1
  · rw [toFinsetPairs_eq_flatten]
    exact (card_pair_list_and_safe addList add_nodup add_lt).2.trans add_len_safe.2

noncomputable def addFinset : Finset (Fin 2 → V5) := Classical.choose addFinset_exists

private lemma mem_addFinset {x : Fin 2 → V5} :
    x ∈ addFinset ↔ ∃ p ∈ addChunks.flatten, decodePair2 p = x :=
  (Classical.choose_spec addFinset_exists).1 x

private lemma addFinset_cards : addFinset.card = 272 ∧ (addFinset.filter isSafe2).card = 152 :=
  (Classical.choose_spec addFinset_exists).2

private lemma drop_subset_S0 : dropFinset ⊆ S0_10D := by
  intro x hx
  rcases mem_dropFinset.mp hx with ⟨p, hp, rfl⟩
  have hlt := List.all_eq_true.mp drop_lt p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  exact (mem_S0_iff_inS0Bool hlt).mpr (List.all_eq_true.mp drop_in_S0 p hp)

private lemma add_disjoint_S0 : Disjoint addFinset S0_10D := by
  rw [Finset.disjoint_left]
  intro x hxA hxS
  rcases mem_addFinset.mp hxA with ⟨p, hp, rfl⟩
  have hlt := List.all_eq_true.mp add_lt p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  have hno := List.all_eq_true.mp add_not_in_S0 p hp
  have hyes := (mem_S0_iff_inS0Bool hlt).mp hxS
  rw [hyes] at hno
  exact Bool.noConfusion hno

lemma addFinset_indep : IsIndep5 2 addFinset := by
  have haux : ∀ L : List (ℕ × ℕ), checkAddIndep L = true →
      ∀ p ∈ L, ∀ q ∈ L, p ≠ q → ¬ (adjNat5 p.1 q.1 = true ∧ adjNat5 p.2 q.2 = true) := by
    intro L hL
    induction L with
    | nil => intro p hp; simp at hp
    | cons hd tl ih =>
      simp only [checkAddIndep, Bool.and_eq_true] at hL
      intro p hp q hq hpq ⟨h1, h2⟩
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · exact hpq rfl
      · have hno := List.all_eq_true.mp hL.1 q hq'
        rw [h1, h2] at hno; exact Bool.noConfusion hno
      · have hno := List.all_eq_true.mp hL.1 p hp'
        have h1' : adjNat5 q.1 p.1 = true := (adjNat5_eq_true_iff _ _).mpr (adj5_symm ((adjNat5_eq_true_iff _ _).mp h1))
        have h2' : adjNat5 q.2 p.2 = true := (adjNat5_eq_true_iff _ _).mpr (adj5_symm ((adjNat5_eq_true_iff _ _).mp h2))
        rw [h1', h2'] at hno; exact Bool.noConfusion hno
      · exact ih hL.2 p hp' q hq' hpq ⟨h1, h2⟩
  have hchunks : ∀ cs : List (List (ℕ × ℕ)), checkAddIndepChunks cs = true →
      ∀ p ∈ cs.flatten, ∀ q ∈ cs.flatten, p ≠ q → ¬ (adjNat5 p.1 q.1 = true ∧ adjNat5 p.2 q.2 = true) := by
    intro cs hcs
    induction cs with
    | nil => intro p hp; simp at hp
    | cons c rest ih =>
      simp only [checkAddIndepChunks, Bool.and_eq_true] at hcs
      intro p hp q hq hpq ⟨h1, h2⟩
      rw [List.flatten_cons, List.mem_append] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact haux c hcs.1.1 p hp q hq hpq ⟨h1, h2⟩
      · rcases List.mem_flatten.mp hq with ⟨c2, hc2, hqc2⟩
        have hcr := List.all_eq_true.mp hcs.1.2 c2 hc2
        have hno := List.all_eq_true.mp (List.all_eq_true.mp hcr p hp) q hqc2
        rw [h1, h2] at hno; exact Bool.noConfusion hno
      · rcases List.mem_flatten.mp hp with ⟨c2, hc2, hpc2⟩
        have hcr := List.all_eq_true.mp hcs.1.2 c2 hc2
        have hno := List.all_eq_true.mp (List.all_eq_true.mp hcr q hq) p hpc2
        have h1' : adjNat5 q.1 p.1 = true := (adjNat5_eq_true_iff _ _).mpr (adj5_symm ((adjNat5_eq_true_iff _ _).mp h1))
        have h2' : adjNat5 q.2 p.2 = true := (adjNat5_eq_true_iff _ _).mpr (adj5_symm ((adjNat5_eq_true_iff _ _).mp h2))
        rw [h1', h2'] at hno; exact Bool.noConfusion hno
      · exact ih hcs.2 p hp q hq hpq ⟨h1, h2⟩
  intro u hu v hv hne hadj
  rcases mem_addFinset.mp hu with ⟨p, hp, rfl⟩
  rcases mem_addFinset.mp hv with ⟨q, hq, rfl⟩
  have hpq : p ≠ q := fun h => hne (by subst h; rfl)
  rw [decodePair2, decodePair2, adjK_pair2_iff] at hadj
  exact hchunks addChunks add_indep_chunks_chk p hp q hq hpq
    ⟨(adjNat5_eq_true_iff _ _).mpr hadj.1, (adjNat5_eq_true_iff _ _).mpr hadj.2⟩

lemma addFinset_sep_S0_sdiff_drop : Sep5 2 addFinset (S0_10D \ dropFinset) := by
  intro u hu v hv hadj
  rcases mem_addFinset.mp hu with ⟨p, hp, rfl⟩
  rcases Finset.mem_sdiff.mp hv with ⟨hvS0, hvNotDrop⟩
  rcases mem_S0_blocks hvS0 with ⟨⟨a, b⟩, hab, x, y, hx, hy, rfl⟩
  rw [decodePair2, decodePair2, adjK_pair2_iff] at hadj
  have hx_t : x ∈ tRegList a := mem_tRegList_of_inTReg hx
  have hy_t : y ∈ tRegList b := mem_tRegList_of_inTReg hy
  have hbx : x ∈ gridAdjList (tGrid7 a) p.1 :=
    mem_gridAdjList_of_mem (tGrid_complete a) hx_t ((adjNat5_eq_true_iff _ _).mpr hadj.1)
  have hby : y ∈ gridAdjList (tGrid7 b) p.2 :=
    mem_gridAdjList_of_mem (tGrid_complete b) hy_t ((adjNat5_eq_true_iff _ _).mpr hadj.2)
  have hall := all_flatten_of_chunks add_vs_S0_chk
  have h1 := List.all_eq_true.mp hall p hp
  have h2 := List.all_eq_true.mp h1 (a, b) hab
  have h3 := List.all_eq_true.mp h2 x hbx
  have h4 := mem_flatten_of_any_contains (List.all_eq_true.mp h3 y hby)
  apply hvNotDrop
  exact mem_dropFinset.mpr ⟨(x, y), h4, rfl⟩

noncomputable def sideCode2 : FlatSideCode evenSet5 oddSet5 2 where
  code := (S0_10D \ dropFinset) ∪ addFinset
  safeSub := ((S0_10D \ dropFinset) ∪ addFinset).filter isSafe2
  indep := ((S0_10D_indep_and_card.1.subset Finset.sdiff_subset).union
    addFinset_indep addFinset_sep_S0_sdiff_drop.symm)
  sub := Finset.filter_subset _ _
  safe _ hy := safeFromEven_of_isSafe2 (Finset.mem_filter.mp hy).2

lemma sideCode2_cards :
    sideCode2.code.card = 134753 ∧ sideCode2.safeSub.card = 27512 := by
  have hdisj : Disjoint (S0_10D \ dropFinset) addFinset :=
    add_disjoint_S0.symm.mono_left Finset.sdiff_subset
  refine ⟨?_, ?_⟩
  · dsimp only [sideCode2]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset drop_subset_S0]
    have h0 := S0_10D_indep_and_card.2
    have hd1 := dropFinset_cards.1
    have ha1 := addFinset_cards.1
    omega
  · dsimp only [sideCode2]
    have hfs : (S0_10D \ dropFinset).filter isSafe2 =
        (S0_10D.filter isSafe2) \ (dropFinset.filter isSafe2) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hfs,
        Finset.card_sdiff_of_subset (Finset.filter_subset_filter isSafe2 drop_subset_S0)]
    have h0 := S0_10D_safe_card
    have hd2 := dropFinset_cards.2
    have ha2 := addFinset_cards.2
    omega

end ShannonC7C9aLB
