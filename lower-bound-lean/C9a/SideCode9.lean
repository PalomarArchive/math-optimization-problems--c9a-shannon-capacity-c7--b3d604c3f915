module

public import C9a.SideCode9A
public import C9a.SideCode9B

@[expose] public section


namespace ShannonC7C9aLB

open scoped Classical

private lemma trie9_sep_0_1_0_1 : trieSep trie9_b0_0 trie9_b1_1 = true := by decide
private lemma trie9_sep_0_1_0_2 : trieSep trie9_b0_0 trie9_b1_2 = true := by decide
private lemma trie9_sep_0_1_0_3 : trieSep trie9_b0_0 trie9_b1_3 = true := by decide
private lemma trie9_sep_0_1_0_7 : trieSep trie9_b0_0 trie9_b1_7 = true := by decide
private lemma trie9_sep_0_1_3_3 : trieSep trie9_b0_3 trie9_b1_3 = true := by decide
private lemma trie9_sep_0_1_3_5 : trieSep trie9_b0_3 trie9_b1_5 = true := by decide
private lemma trie9_sep_0_1 : trieSep trie9_b0 trie9_b1 = true := by
  rw [trie9_b0, trie9_b1, trieSep_succ]
  simp only [trieSepList, List.all_cons, List.all_nil, trie9_sep_0_1_0_1, trie9_sep_0_1_0_2, trie9_sep_0_1_0_3, trie9_sep_0_1_0_7, trie9_sep_0_1_3_3, trie9_sep_0_1_3_5]
  decide

private lemma trie9_sep_0_2_0_0 : trieSep trie9_b0_0 trie9_b2_0 = true := by decide
private lemma trie9_sep_0_2_0_1 : trieSep trie9_b0_0 trie9_b2_1 = true := by decide
private lemma trie9_sep_0_2_0_2 : trieSep trie9_b0_0 trie9_b2_2 = true := by decide
private lemma trie9_sep_0_2_0_3 : trieSep trie9_b0_0 trie9_b2_3 = true := by decide
private lemma trie9_sep_0_2_0_7 : trieSep trie9_b0_0 trie9_b2_7 = true := by decide
private lemma trie9_sep_0_2_3_0 : trieSep trie9_b0_3 trie9_b2_0 = true := by decide
private lemma trie9_sep_0_2_3_3 : trieSep trie9_b0_3 trie9_b2_3 = true := by decide
private lemma trie9_sep_0_2_3_5 : trieSep trie9_b0_3 trie9_b2_5 = true := by decide
private lemma trie9_sep_0_2 : trieSep trie9_b0 trie9_b2 = true := by
  rw [trie9_b0, trie9_b2, trieSep_succ]
  simp only [trieSepList, List.all_cons, List.all_nil, trie9_sep_0_2_0_0, trie9_sep_0_2_0_1, trie9_sep_0_2_0_2, trie9_sep_0_2_0_3, trie9_sep_0_2_0_7, trie9_sep_0_2_3_0, trie9_sep_0_2_3_3, trie9_sep_0_2_3_5]
  decide

private lemma trie9_sep_0_3_0_0 : trieSep trie9_b0_0 trie9_b3_0 = true := by decide
private lemma trie9_sep_0_3_0_1 : trieSep trie9_b0_0 trie9_b3_1 = true := by decide
private lemma trie9_sep_0_3_0_2 : trieSep trie9_b0_0 trie9_b3_2 = true := by decide
private lemma trie9_sep_0_3_0_3 : trieSep trie9_b0_0 trie9_b3_3 = true := by decide
private lemma trie9_sep_0_3_0_7 : trieSep trie9_b0_0 trie9_b3_7 = true := by decide
private lemma trie9_sep_0_3_3_0 : trieSep trie9_b0_3 trie9_b3_0 = true := by decide
private lemma trie9_sep_0_3_3_3 : trieSep trie9_b0_3 trie9_b3_3 = true := by decide
private lemma trie9_sep_0_3_3_5 : trieSep trie9_b0_3 trie9_b3_5 = true := by decide
private lemma trie9_sep_0_3 : trieSep trie9_b0 trie9_b3 = true := by
  rw [trie9_b0, trie9_b3, trieSep_succ]
  simp only [trieSepList, List.all_cons, List.all_nil, trie9_sep_0_3_0_0, trie9_sep_0_3_0_1, trie9_sep_0_3_0_2, trie9_sep_0_3_0_3, trie9_sep_0_3_0_7, trie9_sep_0_3_3_0, trie9_sep_0_3_3_3, trie9_sep_0_3_3_5]
  decide

private lemma trie9_sep_0_7_0_1 : trieSep trie9_b0_0 trie9_b7_1 = true := by decide
private lemma trie9_sep_0_7_0_2 : trieSep trie9_b0_0 trie9_b7_2 = true := by decide
private lemma trie9_sep_0_7_0_3 : trieSep trie9_b0_0 trie9_b7_3 = true := by decide
private lemma trie9_sep_0_7_0_7 : trieSep trie9_b0_0 trie9_b7_7 = true := by decide
private lemma trie9_sep_0_7_3_3 : trieSep trie9_b0_3 trie9_b7_3 = true := by decide
private lemma trie9_sep_0_7_3_5 : trieSep trie9_b0_3 trie9_b7_5 = true := by decide
private lemma trie9_sep_0_7 : trieSep trie9_b0 trie9_b7 = true := by
  rw [trie9_b0, trie9_b7, trieSep_succ]
  simp only [trieSepList, List.all_cons, List.all_nil, trie9_sep_0_7_0_1, trie9_sep_0_7_0_2, trie9_sep_0_7_0_3, trie9_sep_0_7_0_7, trie9_sep_0_7_3_3, trie9_sep_0_7_3_5]
  decide

private lemma trie9_sep_1_7_1_1 : trieSep trie9_b1_1 trie9_b7_1 = true := by decide
private lemma trie9_sep_1_7_1_7 : trieSep trie9_b1_1 trie9_b7_7 = true := by decide
private lemma trie9_sep_1_7_2_2 : trieSep trie9_b1_2 trie9_b7_2 = true := by decide
private lemma trie9_sep_1_7_3_3 : trieSep trie9_b1_3 trie9_b7_3 = true := by decide
private lemma trie9_sep_1_7_3_5 : trieSep trie9_b1_3 trie9_b7_5 = true := by decide
private lemma trie9_sep_1_7_5_3 : trieSep trie9_b1_5 trie9_b7_3 = true := by decide
private lemma trie9_sep_1_7_5_5 : trieSep trie9_b1_5 trie9_b7_5 = true := by decide
private lemma trie9_sep_1_7_6_2 : trieSep trie9_b1_6 trie9_b7_2 = true := by decide
private lemma trie9_sep_1_7_6_5 : trieSep trie9_b1_6 trie9_b7_5 = true := by decide
private lemma trie9_sep_1_7_6_7 : trieSep trie9_b1_6 trie9_b7_7 = true := by decide
private lemma trie9_sep_1_7_7_1 : trieSep trie9_b1_7 trie9_b7_1 = true := by decide
private lemma trie9_sep_1_7_7_7 : trieSep trie9_b1_7 trie9_b7_7 = true := by decide
private lemma trie9_sep_1_7 : trieSep trie9_b1 trie9_b7 = true := by
  rw [trie9_b1, trie9_b7, trieSep_succ]
  simp only [trieSepList, List.all_cons, List.all_nil, trie9_sep_1_7_1_1, trie9_sep_1_7_1_7, trie9_sep_1_7_2_2, trie9_sep_1_7_3_3, trie9_sep_1_7_3_5, trie9_sep_1_7_5_3, trie9_sep_1_7_5_5, trie9_sep_1_7_6_2, trie9_sep_1_7_6_5, trie9_sep_1_7_6_7, trie9_sep_1_7_7_1, trie9_sep_1_7_7_7]
  decide

private lemma trie9_sep_2_6_0_1 : trieSep trie9_b2_0 trie9_b6_1 = true := by decide
private lemma trie9_sep_2_6_0_2 : trieSep trie9_b2_0 trie9_b6_2 = true := by decide
private lemma trie9_sep_2_6_0_3 : trieSep trie9_b2_0 trie9_b6_3 = true := by decide
private lemma trie9_sep_2_6_0_7 : trieSep trie9_b2_0 trie9_b6_7 = true := by decide
private lemma trie9_sep_2_6_1_1 : trieSep trie9_b2_1 trie9_b6_1 = true := by decide
private lemma trie9_sep_2_6_1_7 : trieSep trie9_b2_1 trie9_b6_7 = true := by decide
private lemma trie9_sep_2_6_2_2 : trieSep trie9_b2_2 trie9_b6_2 = true := by decide
private lemma trie9_sep_2_6_3_3 : trieSep trie9_b2_3 trie9_b6_3 = true := by decide
private lemma trie9_sep_2_6_5_3 : trieSep trie9_b2_5 trie9_b6_3 = true := by decide
private lemma trie9_sep_2_6_6_2 : trieSep trie9_b2_6 trie9_b6_2 = true := by decide
private lemma trie9_sep_2_6_6_7 : trieSep trie9_b2_6 trie9_b6_7 = true := by decide
private lemma trie9_sep_2_6_7_1 : trieSep trie9_b2_7 trie9_b6_1 = true := by decide
private lemma trie9_sep_2_6_7_7 : trieSep trie9_b2_7 trie9_b6_7 = true := by decide
private lemma trie9_sep_2_6 : trieSep trie9_b2 trie9_b6 = true := by
  rw [trie9_b2, trie9_b6, trieSep_succ]
  simp only [trieSepList, List.all_cons, List.all_nil, trie9_sep_2_6_0_1, trie9_sep_2_6_0_2, trie9_sep_2_6_0_3, trie9_sep_2_6_0_7, trie9_sep_2_6_1_1, trie9_sep_2_6_1_7, trie9_sep_2_6_2_2, trie9_sep_2_6_3_3, trie9_sep_2_6_5_3, trie9_sep_2_6_6_2, trie9_sep_2_6_6_7, trie9_sep_2_6_7_1, trie9_sep_2_6_7_7]
  decide

private lemma trie9_sep_3_5_0_1 : trieSep trie9_b3_0 trie9_b5_1 = true := by decide
private lemma trie9_sep_3_5_0_2 : trieSep trie9_b3_0 trie9_b5_2 = true := by decide
private lemma trie9_sep_3_5_0_3 : trieSep trie9_b3_0 trie9_b5_3 = true := by decide
private lemma trie9_sep_3_5_1_1 : trieSep trie9_b3_1 trie9_b5_1 = true := by decide
private lemma trie9_sep_3_5_2_2 : trieSep trie9_b3_2 trie9_b5_2 = true := by decide
private lemma trie9_sep_3_5_3_3 : trieSep trie9_b3_3 trie9_b5_3 = true := by decide
private lemma trie9_sep_3_5_5_3 : trieSep trie9_b3_5 trie9_b5_3 = true := by decide
private lemma trie9_sep_3_5_6_2 : trieSep trie9_b3_6 trie9_b5_2 = true := by decide
private lemma trie9_sep_3_5_7_1 : trieSep trie9_b3_7 trie9_b5_1 = true := by decide
private lemma trie9_sep_3_5 : trieSep trie9_b3 trie9_b5 = true := by
  rw [trie9_b3, trie9_b5, trieSep_succ]
  simp only [trieSepList, List.all_cons, List.all_nil, trie9_sep_3_5_0_1, trie9_sep_3_5_0_2, trie9_sep_3_5_0_3, trie9_sep_3_5_1_1, trie9_sep_3_5_2_2, trie9_sep_3_5_3_3, trie9_sep_3_5_5_3, trie9_sep_3_5_6_2, trie9_sep_3_5_7_1]
  decide

private lemma trie9_sep_5_6_1_1 : trieSep trie9_b5_1 trie9_b6_1 = true := by decide
private lemma trie9_sep_5_6_1_7 : trieSep trie9_b5_1 trie9_b6_7 = true := by decide
private lemma trie9_sep_5_6_2_2 : trieSep trie9_b5_2 trie9_b6_2 = true := by decide
private lemma trie9_sep_5_6_3_3 : trieSep trie9_b5_3 trie9_b6_3 = true := by decide
private lemma trie9_sep_5_6 : trieSep trie9_b5 trie9_b6 = true := by
  rw [trie9_b5, trie9_b6, trieSep_succ]
  simp only [trieSepList, List.all_cons, List.all_nil, trie9_sep_5_6_1_1, trie9_sep_5_6_1_7, trie9_sep_5_6_2_2, trie9_sep_5_6_3_3]
  decide

private lemma trie9_sep_6_7_1_1 : trieSep trie9_b6_1 trie9_b7_1 = true := by decide
private lemma trie9_sep_6_7_1_7 : trieSep trie9_b6_1 trie9_b7_7 = true := by decide
private lemma trie9_sep_6_7_2_2 : trieSep trie9_b6_2 trie9_b7_2 = true := by decide
private lemma trie9_sep_6_7_3_3 : trieSep trie9_b6_3 trie9_b7_3 = true := by decide
private lemma trie9_sep_6_7_3_5 : trieSep trie9_b6_3 trie9_b7_5 = true := by decide
private lemma trie9_sep_6_7_7_1 : trieSep trie9_b6_7 trie9_b7_1 = true := by decide
private lemma trie9_sep_6_7_7_7 : trieSep trie9_b6_7 trie9_b7_7 = true := by decide
private lemma trie9_sep_6_7 : trieSep trie9_b6 trie9_b7 = true := by
  rw [trie9_b6, trie9_b7, trieSep_succ]
  simp only [trieSepList, List.all_cons, List.all_nil, trie9_sep_6_7_1_1, trie9_sep_6_7_1_7, trie9_sep_6_7_2_2, trie9_sep_6_7_3_3, trie9_sep_6_7_3_5, trie9_sep_6_7_7_1, trie9_sep_6_7_7_7]
  decide

def trie9 : CodeTrie 9 := [(0, trie9_b0), (1, trie9_b1), (2, trie9_b2), (3, trie9_b3), (5, trie9_b5), (6, trie9_b6), (7, trie9_b7)]

lemma trie9_indep : trieIndep trie9 = true := by
  rw [trie9, trieIndep_succ]
  simp only [trieIndepList, List.all_cons, List.all_nil, trie9_b0_indep, trie9_b1_indep, trie9_b2_indep, trie9_b3_indep, trie9_b5_indep, trie9_b6_indep, trie9_b7_indep, trie9_sep_0_1, trie9_sep_0_2, trie9_sep_0_3, trie9_sep_0_7, trie9_sep_1_7, trie9_sep_2_6, trie9_sep_3_5, trie9_sep_5_6, trie9_sep_6_7]
  decide

private lemma trie9_cnt : (trieCount profStar trie9).1 = 121990665472888522579951 ∧
    2 * ((trieCount profStar trie9).1 - (trieCount profStar trie9).2.1) +
    ((trieCount profStar trie9).2.2.1 - (trieCount profStar trie9).2.2.2).toNat = 88970294425119148350542 := by
  rw [trie9, trieCount_succ]; simp only [List.foldr, trie9_b0_cnt, trie9_b1_cnt, trie9_b2_cnt, trie9_b3_cnt, trie9_b5_cnt, trie9_b6_cnt, trie9_b7_cnt]; decide

noncomputable def sideCode9 : FlatSideCode evenSet5 oddSet5 9 :=
  mkFlatSideCodeOfTrie starFamily evenSet5 oddSet5 trie9 trie9_indep

lemma sideCode9_cards : sideCode9.code.card = 121990665472888522579951 ∧ sideCode9.safeSub.card = 44485147212559574175271 :=
  mkFlatSideCodeOfTrie_cards starFamily evenSet5 oddSet5 profStar profStar_matches trie9 trie9_indep trie9_cnt.1 trie9_cnt.2

end ShannonC7C9aLB
