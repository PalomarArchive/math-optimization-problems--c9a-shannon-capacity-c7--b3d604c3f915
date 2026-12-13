module

public import C9a.BlockDAG

@[expose] public section


namespace ShannonC7C9aLB

def q40 : ℕ := 32588407947990178053791872645941782299736

private lemma step_mul {e1 e2 e3 U1 n1 U2 n2 U3 n3 : ℕ} (k : ℕ)
    (h1 : q40 ^ e1 ≤ U1 * 10 ^ n1)
    (h2 : q40 ^ e2 ≤ U2 * 10 ^ n2)
    (hU : U1 * U2 ≤ U3 * 10 ^ k)
    (he : e1 + e2 = e3)
    (hn : n1 + n2 + k = n3) :
    q40 ^ e3 ≤ U3 * 10 ^ n3 := by
  rw [← he, ← hn, Nat.pow_add]
  calc q40 ^ e1 * q40 ^ e2
      ≤ (U1 * 10 ^ n1) * (U2 * 10 ^ n2) := Nat.mul_le_mul h1 h2
    _ = (U1 * U2) * (10 ^ n1 * 10 ^ n2) := by ac_rfl
    _ ≤ (U3 * 10 ^ k) * (10 ^ n1 * 10 ^ n2) := Nat.mul_le_mul_right _ hU
    _ = U3 * (10 ^ n1 * 10 ^ n2 * 10 ^ k) := by ac_rfl
    _ = U3 * 10 ^ (n1 + n2 + k) := by rw [Nat.pow_add, Nat.pow_add]

private lemma p_1 : q40 ^ 1 ≤ q40 * 10 ^ 0 := by simp
private lemma p_2 : q40 ^ 2 ≤ 106200433258462940752425256461625325183131344378917974909532 * 10 ^ 22 :=
  step_mul 22 p_1 p_1 (by decide) (by omega) (by omega)
private lemma p_4 : q40 ^ 4 ≤ 112785320242852415115249078151130032332238301497453845295058 * 10 ^ 103 :=
  step_mul 59 p_2 p_2 (by decide) (by omega) (by omega)
private lemma p_8 : q40 ^ 8 ≤ 127205284622827747620697038452696770407373629778032077936184 * 10 ^ 265 :=
  step_mul 59 p_4 p_4 (by decide) (by omega) (by omega)
private lemma p_16 : q40 ^ 16 ≤ 161811844359746174262565853149391119345013212580009681266726 * 10 ^ 589 :=
  step_mul 59 p_8 p_8 (by decide) (by omega) (by omega)
private lemma p_32 : q40 ^ 32 ≤ 261830729751027197881595516356247672529007587318301289226708 * 10 ^ 1237 :=
  step_mul 59 p_16 p_16 (by decide) (by omega) (by omega)
private lemma p_64 : q40 ^ 64 ≤ 685553310419554390043726714192567324564580008020718596914621 * 10 ^ 2533 :=
  step_mul 59 p_32 p_32 (by decide) (by omega) (by omega)
private lemma p_128 : q40 ^ 128 ≤ 469983341427209901815041673505240583307630144834187595820448 * 10 ^ 5126 :=
  step_mul 60 p_64 p_64 (by decide) (by omega) (by omega)
private lemma p_256 : q40 ^ 256 ≤ 220884341219085355109138799745265847665806927225263797875724 * 10 ^ 10312 :=
  step_mul 60 p_128 p_128 (by decide) (by omega) (by omega)
private lemma p_512 : q40 ^ 512 ≤ 487898921957893296200646065418254796477785359270904097704326 * 10 ^ 20683 :=
  step_mul 59 p_256 p_256 (by decide) (by omega) (by omega)
private lemma p_640 : q40 ^ 640 ≤ 229304365620504203215178519276181756997305789916993306451429 * 10 ^ 25869 :=
  step_mul 60 p_512 p_128 (by decide) (by omega) (by omega)
private lemma p_672 : q40 ^ 672 ≤ 600389293855129680493784736465873427244060526435891374644399 * 10 ^ 27165 :=
  step_mul 59 p_640 p_32 (by decide) (by omega) (by omega)
private lemma p_688 : q40 ^ 688 ≤ 971500989725441539924164787409111236924054553087434625733329 * 10 ^ 27813 :=
  step_mul 59 p_672 p_16 (by decide) (by omega) (by omega)
private lemma p_696 : q40 ^ 696 ≤ 123580059909383646353425410312799082048628649456406556480899 * 10 ^ 28138 :=
  step_mul 60 p_688 p_8 (by decide) (by omega) (by omega)
private lemma p_700 : q40 ^ 700 ≤ 139380166325107215658189056591135362216254377326401184823738 * 10 ^ 28300 :=
  step_mul 59 p_696 p_4 (by decide) (by omega) (by omega)

private lemma pow_split3 (a n1 n2 n3 m : ℕ) (h : m = n1 + n2 + n3) :
    a ^ m = (a ^ n1 * a ^ n2) * a ^ n3 := by
  rw [h, Nat.pow_add, Nat.pow_add]

private lemma mul_lt_mul_pow_right {a b c k : ℕ} (h : a < b) (hc : 0 < c) :
    a * c ^ k < b * c ^ k :=
  Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hc)

private lemma power_bound_700_q40 : q40 ^ 700 < M_exact * (10 : ℕ) ^ (40 * 700) := by
  have hcmp : 139380166325107215658189056591135362216254377326401184823738 * (10 ^ 150 * 10 ^ 150) < M_exact := by decide
  have hpow : (10 : ℕ) ^ 28300 = (10 ^ 150 * 10 ^ 150) * 10 ^ (40 * 700) :=
    pow_split3 10 150 150 (40 * 700) 28300 (by omega)
  calc q40 ^ 700
      ≤ 139380166325107215658189056591135362216254377326401184823738 * 10 ^ 28300 := p_700
    _ = (139380166325107215658189056591135362216254377326401184823738 * (10 ^ 150 * 10 ^ 150)) * 10 ^ (40 * 700) := by
      rw [hpow, ← Nat.mul_assoc]
    _ < M_exact * 10 ^ (40 * 700) := mul_lt_mul_pow_right hcmp (by omega)

private lemma power_bound_700_aux {b : ℕ} (hb : b = q40) :
    b ^ 700 < M_exact * (10 : ℕ) ^ (40 * 700) := by
  rw [hb]; exact power_bound_700_q40

theorem power_bound_700 :
    (32588407947990178053791872645941782299736 : ℕ) ^ 700 < M_exact * (10 : ℕ) ^ (40 * 700) :=
  power_bound_700_aux rfl

theorem power_bound_700_any (f : ℕ → ℕ → ℕ) (hf : ∀ a n, f a n = a ^ n) :
    f 32588407947990178053791872645941782299736 700 < M_exact * f 10 (40 * 700) := by
  rw [hf, hf]
  exact power_bound_700

end ShannonC7C9aLB
