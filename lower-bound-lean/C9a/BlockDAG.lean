module

public import C9a.Exchange10D
public import C9a.SideCodes3to7
public import C9a.SideCode8
public import C9a.SideCode9

@[expose] public section

/-!
106-node construction DAG, 8 templates (`tmpl0`–`tmpl7`, corresponding to BPZ `S3b`
classes `B, V, H, D, A, N, N, A`), and 49 four-template products (`prodSet5 ×4`,
following BPZ `K4a`) assembling `finalSet` in dimension 700.

Attribution & Modifications (Apache-2.0 §4(b)):
Outer substitution label structure (`S3b` triples and 49-word `K4a` terminal code) is
adapted from `ShannonBounds/Substitutions.lean` and `ShannonBounds/TerminalCodes.lean` in
`spectra-research/shannon-capacity-lean` (Copyright (c) 2026 Pjotr Buys, Sven Polak,
Jeroen Zuiddam, Apache-2.0, commit `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`). Concrete
factor choices, side codes, 106-node DAG schedule, and Lean 4.36.0 structural cardinality
proofs were constructed by G. Du (2026).
-/

namespace ShannonC7C9aLB

open scoped Classical

noncomputable def node0 : ColoredSys 1 := baseSys
lemma node0_flat : IsFlat reg5N reg5AD node0 := baseSys_isFlat
lemma node0_frame : SameFrame node0 node0 := SameFrame.refl _
private lemma node0_cards :
    (node0.reg 0).card = 359 ∧ (node0.reg 1).card = 322 ∧ (node0.reg 2).card = 19 ∧ (node0.reg 3).card = 26 ∧
    (node0.reg 4).card = 8 ∧ (node0.reg 5).card = 8 ∧ (node0.reg 6).card = 8 := by
  exact baseSys_cards

noncomputable def node1 : ColoredSys 1 := flipSys node0
lemma node1_flat : IsFlat reg5N reg5AD node1 := isFlat_flip node0_flat
lemma node1_frame : SameFrame node1 node1 := SameFrame.refl _
private lemma node1_cards :
    (node1.reg 0).card = 359 ∧ (node1.reg 1).card = 322 ∧ (node1.reg 2).card = 26 ∧ (node1.reg 3).card = 19 ∧
    (node1.reg 4).card = 8 ∧ (node1.reg 5).card = 8 ∧ (node1.reg 6).card = 8 := by
  rcases node0_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node2 : ColoredSys 2 := prodSys node1 node0
lemma node2_flat : IsFlat reg5N reg5AD node2 := isFlat_prod node1_flat node0_flat
lemma node2_frame : SameFrame node2 node2 := SameFrame.refl _
private lemma node2_cards :
    (node2.reg 0).card = 129601 ∧ (node2.reg 1).card = 105709 ∧ (node2.reg 2).card = 16744 ∧ (node2.reg 3).card = 12236 ∧
    (node2.reg 4).card = 5152 ∧ (node2.reg 5).card = 5152 ∧ (node2.reg 6).card = 5152 := by
  have hc := hSys_cards node1 node1 node0 (SameFrame.refl node1)
    (ownCode node1) (ownSep node1) (ownCode node1) (ownSep node1)
    (ownCode_indep node1) (ownSep_subset node1) (ownSep_sep_N node1)
    (ownCode_indep node1) (ownSep_subset node1) (ownSep_sep_N node1)
  have ho1 := ownCode_card node1; have ho2 := ownSep_card node1
  rcases node1_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node2, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node3 : ColoredSys 3 := prodSys node2 node0
lemma node3_flat : IsFlat reg5N reg5AD node3 := isFlat_prod node2_flat node0_flat
lemma node3_frame : SameFrame node3 node3 := SameFrame.refl _
private lemma node3_cards :
    (node3.reg 0).card = 46990439 ∧ (node3.reg 1).card = 35342398 ∧ (node3.reg 2).card = 8140002 ∧ (node3.reg 3).card = 5948463 ∧
    (node3.reg 4).card = 2504616 ∧ (node3.reg 5).card = 2504616 ∧ (node3.reg 6).card = 2504616 := by
  have hc := hSys_cards node2 node2 node0 (SameFrame.refl node2)
    (ownCode node2) (ownSep node2) (ownCode node2) (ownSep node2)
    (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2)
    (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2)
  have ho1 := ownCode_card node2; have ho2 := ownSep_card node2
  rcases node2_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node3, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node4 : ColoredSys 4 := prodSys node3 node0
lemma node4_flat : IsFlat reg5N reg5AD node4 := isFlat_prod node3_flat node0_flat
lemma node4_frame : SameFrame node4 node4 := SameFrame.refl _
private lemma node4_cards :
    (node4.reg 0).card = 17094983041 ∧ (node4.reg 1).card = 12014233081 ∧ (node4.reg 2).card = 3539982992 ∧ (node4.reg 3).card = 2586910648 ∧
    (node4.reg 4).card = 1089225536 ∧ (node4.reg 5).card = 1089225536 ∧ (node4.reg 6).card = 1089225536 := by
  have hc := hSys_cards node3 node3 node0 (SameFrame.refl node3)
    (ownCode node3) (ownSep node3) (ownCode node3) (ownSep node3)
    (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3)
    (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3)
  have ho1 := ownCode_card node3; have ho2 := ownSep_card node3
  rcases node3_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node4, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node5 : ColoredSys 5 := prodSys node4 node1
lemma node5_flat : IsFlat reg5N reg5AD node5 := isFlat_prod node4_flat node1_flat
lemma node5_frame : SameFrame node5 node5 := SameFrame.refl _
private lemma node5_cards :
    (node5.reg 0).card = 6235129209959 ∧ (node5.reg 1).card = 4144293265882 ∧ (node5.reg 2).card = 1368144951963 ∧ (node5.reg 3).card = 1145355288762 ∧
    (node5.reg 4).card = 446844487240 ∧ (node5.reg 5).card = 446844487240 ∧ (node5.reg 6).card = 446844487240 := by
  have hc := hSys_cards node4 node4 node1 (SameFrame.refl node4)
    (ownCode node4) (ownSep node4) (ownCode node4) (ownSep node4)
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
  have ho1 := ownCode_card node4; have ho2 := ownSep_card node4
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node5, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node6 : ColoredSys 6 := prodSys node5 node0
lemma node6_flat : IsFlat reg5N reg5AD node6 := isFlat_prod node5_flat node0_flat
lemma node6_frame : SameFrame node6 node6 := SameFrame.refl _
private lemma node6_cards :
    (node6.reg 0).card = 2278627390226881 ∧ (node6.reg 1).card = 1447569942446629 ∧ (node6.reg 2).card = 548294299445018 ∧ (node6.reg 3).card = 447545975033122 ∧
    (node6.reg 4).card = 177038271018336 ∧ (node6.reg 5).card = 177038271018336 ∧ (node6.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node5 node5 node0 (SameFrame.refl node5)
    (ownCode node5) (ownSep node5) (ownCode node5) (ownSep node5)
    (ownCode_indep node5) (ownSep_subset node5) (ownSep_sep_N node5)
    (ownCode_indep node5) (ownSep_subset node5) (ownSep_sep_N node5)
  have ho1 := ownCode_card node5; have ho2 := ownSep_card node5
  rcases node5_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node6, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node7 : ColoredSys 7 := prodSys node6 node1
lemma node7_flat : IsFlat reg5N reg5AD node7 := isFlat_prod node6_flat node1_flat
lemma node7_frame : SameFrame node7 node7 := SameFrame.refl _
private lemma node7_cards :
    (node7.reg 0).card = 833960677483100519 ∧ (node7.reg 1).card = 510930333819330838 ∧ (node7.reg 2).card = 204054593327781747 ∧ (node7.reg 3).card = 181746622464277638 ∧
    (node7.reg 4).card = 68586882807477224 ∧ (node7.reg 5).card = 68586882807477224 ∧ (node7.reg 6).card = 68586882807477224 := by
  have hc := hSys_cards node6 node6 node1 (SameFrame.refl node6)
    (ownCode node6) (ownSep node6) (ownCode node6) (ownSep node6)
    (ownCode_indep node6) (ownSep_subset node6) (ownSep_sep_N node6)
    (ownCode_indep node6) (ownSep_subset node6) (ownSep_sep_N node6)
  have ho1 := ownCode_card node6; have ho2 := ownSep_card node6
  rcases node6_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node7, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node8 : ColoredSys 3 :=
  hSys node2 node2 node0 (SameFrame.refl node2)
    sideCode2.code sideCode2.safeSub sideCode2.code sideCode2.safeSub
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat)
lemma node8_frame : SameFrame node8 node3 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node8_cards :
    (node8.reg 0).card = 46990439 ∧ (node8.reg 1).card = 35276338 ∧ (node8.reg 2).card = 8179834 ∧ (node8.reg 3).card = 5977571 ∧
    (node8.reg 4).card = 2504616 ∧ (node8.reg 5).card = 2504616 ∧ (node8.reg 6).card = 2504616 := by
  have hc := hSys_cards node2 node2 node0 (SameFrame.refl node2)
    sideCode2.code sideCode2.safeSub sideCode2.code sideCode2.safeSub
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat)
  have hsc := sideCode2_cards
  rcases node2_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node8] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node9 : ColoredSys 4 :=
  hSys node3 node8 node0 (node3_frame.trans node8_frame.symm)
    sideCode3.code sideCode3.safeSub sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat)
lemma node9_frame : SameFrame node9 node4 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node9_cards :
    (node9.reg 0).card = 17094983041 ∧ (node9.reg 1).card = 11937069511 ∧ (node9.reg 2).card = 3586796148 ∧ (node9.reg 3).card = 2621120262 ∧
    (node9.reg 4).card = 1089225536 ∧ (node9.reg 5).card = 1089225536 ∧ (node9.reg 6).card = 1089225536 := by
  have hc := hSys_cards node3 node8 node0 (node3_frame.trans node8_frame.symm)
    sideCode3.code sideCode3.safeSub sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat)
  have hsc := sideCode3_cards
  rcases node3_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node8_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node9] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node10 : ColoredSys 5 :=
  hSys node4 node9 node1 (node4_frame.trans node9_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
lemma node10_frame : SameFrame node10 node5 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node10_cards :
    (node10.reg 0).card = 6235129209959 ∧ (node10.reg 1).card = 4087664672062 ∧ (node10.reg 2).card = 1397478635819 ∧ (node10.reg 3).card = 1175884260166 ∧
    (node10.reg 4).card = 446844487240 ∧ (node10.reg 5).card = 446844487240 ∧ (node10.reg 6).card = 446844487240 := by
  have hc := hSys_cards node4 node9 node1 (node4_frame.trans node9_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node9_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node10] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node11 : ColoredSys 6 :=
  hSys node5 node10 node0 (node5_frame.trans node10_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node5_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node5_flat)
lemma node11_frame : SameFrame node11 node6 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node11_cards :
    (node11.reg 0).card = 2278627390226881 ∧ (node11.reg 1).card = 1413886679814799 ∧ (node11.reg 2).card = 567317459050870 ∧ (node11.reg 3).card = 464375402082140 ∧
    (node11.reg 4).card = 177038271018336 ∧ (node11.reg 5).card = 177038271018336 ∧ (node11.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node5 node10 node0 (node5_frame.trans node10_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node5_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node5_flat)
  have hsc := sideCode5_cards
  rcases node5_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node10_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node11] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node12 : ColoredSys 7 :=
  hSys node6 node11 node1 (node6_frame.trans node11_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node6_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node6_flat)
lemma node12_frame : SameFrame node12 node7 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node12_cards :
    (node12.reg 0).card = 833960677483100519 ∧ (node12.reg 1).card = 493168194198424078 ∧ (node12.reg 2).card = 213342999663659599 ∧ (node12.reg 3).card = 191493943895778866 ∧
    (node12.reg 4).card = 68586882807477224 ∧ (node12.reg 5).card = 68586882807477224 ∧ (node12.reg 6).card = 68586882807477224 := by
  have hc := hSys_cards node6 node11 node1 (node6_frame.trans node11_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node6_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node6_flat)
  have hsc := sideCode6_cards
  rcases node6_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node11_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node12] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node13 : ColoredSys 8 :=
  hSys node7 node12 node1 (node7_frame.trans node12_frame.symm)
    sideCode7.code sideCode7.safeSub sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node7_flat) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node7_flat)
lemma node13_frame : SameFrame node13 node13 := SameFrame.refl _
private lemma node13_cards :
    (node13.reg 0).card = 305564702669106036481 ∧ (node13.reg 1).card = 173203934856257341111 ∧ (node13.reg 2).card = 79768278905893115862 ∧ (node13.reg 3).card = 76811979322286207988 ∧
    (node13.reg 4).card = 26172418934562312832 ∧ (node13.reg 5).card = 26172418934562312832 ∧ (node13.reg 6).card = 26172418934562312832 := by
  have hc := hSys_cards node7 node12 node1 (node7_frame.trans node12_frame.symm)
    sideCode7.code sideCode7.safeSub sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node7_flat) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node7_flat)
  have hsc := sideCode7_cards
  rcases node7_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node12_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node13] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node14 : ColoredSys 8 := flipSys node13
lemma node14_frame : SameFrame node14 node14 := SameFrame.refl _
private lemma node14_cards :
    (node14.reg 0).card = 305564702669106036481 ∧ (node14.reg 1).card = 173203934856257341111 ∧ (node14.reg 2).card = 76811979322286207988 ∧ (node14.reg 3).card = 79768278905893115862 ∧
    (node14.reg 4).card = 26172418934562312832 ∧ (node14.reg 5).card = 26172418934562312832 ∧ (node14.reg 6).card = 26172418934562312832 := by
  rcases node13_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node15 : ColoredSys 2 := flipSys node2
lemma node15_flat : IsFlat reg5N reg5AD node15 := isFlat_flip node2_flat
lemma node15_frame : SameFrame node15 node15 := SameFrame.refl _
private lemma node15_cards :
    (node15.reg 0).card = 129601 ∧ (node15.reg 1).card = 105709 ∧ (node15.reg 2).card = 12236 ∧ (node15.reg 3).card = 16744 ∧
    (node15.reg 4).card = 5152 ∧ (node15.reg 5).card = 5152 ∧ (node15.reg 6).card = 5152 := by
  rcases node2_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node16 : ColoredSys 3 := flipSys node3
lemma node16_flat : IsFlat reg5N reg5AD node16 := isFlat_flip node3_flat
lemma node16_frame : SameFrame node16 node16 := SameFrame.refl _
private lemma node16_cards :
    (node16.reg 0).card = 46990439 ∧ (node16.reg 1).card = 35342398 ∧ (node16.reg 2).card = 5948463 ∧ (node16.reg 3).card = 8140002 ∧
    (node16.reg 4).card = 2504616 ∧ (node16.reg 5).card = 2504616 ∧ (node16.reg 6).card = 2504616 := by
  rcases node3_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node17 : ColoredSys 5 := prodSys node4 node0
lemma node17_flat : IsFlat reg5N reg5AD node17 := isFlat_prod node4_flat node0_flat
lemma node17_frame : SameFrame node17 node17 := SameFrame.refl _
private lemma node17_cards :
    (node17.reg 0).card = 6235129209959 ∧ (node17.reg 1).card = 4144293265882 ∧ (node17.reg 2).card = 1452244583530 ∧ (node17.reg 3).card = 1061255657195 ∧
    (node17.reg 4).card = 446844487240 ∧ (node17.reg 5).card = 446844487240 ∧ (node17.reg 6).card = 446844487240 := by
  have hc := hSys_cards node4 node4 node0 (SameFrame.refl node4)
    (ownCode node4) (ownSep node4) (ownCode node4) (ownSep node4)
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
  have ho1 := ownCode_card node4; have ho2 := ownSep_card node4
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node17, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node18 : ColoredSys 6 := prodSys node17 node0
lemma node18_flat : IsFlat reg5N reg5AD node18 := isFlat_prod node17_flat node0_flat
lemma node18_frame : SameFrame node18 node18 := SameFrame.refl _
private lemma node18_cards :
    (node18.reg 0).card = 2278627390226881 ∧ (node18.reg 1).card = 1447569942446629 ∧ (node18.reg 2).card = 575374380809592 ∧ (node18.reg 3).card = 420465893668548 ∧
    (node18.reg 4).card = 177038271018336 ∧ (node18.reg 5).card = 177038271018336 ∧ (node18.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node17 node17 node0 (SameFrame.refl node17)
    (ownCode node17) (ownSep node17) (ownCode node17) (ownSep node17)
    (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17)
    (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17)
  have ho1 := ownCode_card node17; have ho2 := ownSep_card node17
  rcases node17_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node18, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node19 : ColoredSys 3 :=
  hSys node2 node2 node0 (SameFrame.refl node2)
    sideCode2.code sideCode2.safeSub (ownCode node2) (ownSep node2)
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2)
lemma node19_frame : SameFrame node19 node3 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node19_cards :
    (node19.reg 0).card = 46990439 ∧ (node19.reg 1).card = 35304230 ∧ (node19.reg 2).card = 8179834 ∧ (node19.reg 3).card = 5948463 ∧
    (node19.reg 4).card = 2504616 ∧ (node19.reg 5).card = 2504616 ∧ (node19.reg 6).card = 2504616 := by
  have hc := hSys_cards node2 node2 node0 (SameFrame.refl node2)
    sideCode2.code sideCode2.safeSub (ownCode node2) (ownSep node2)
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2)
  have ho1 := ownCode_card node2; have ho2 := ownSep_card node2
  have hsc := sideCode2_cards
  rcases node2_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node19] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node20 : ColoredSys 4 :=
  hSys node3 node19 node0 (node3_frame.trans node19_frame.symm)
    sideCode3.code sideCode3.safeSub sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat)
lemma node20_frame : SameFrame node20 node4 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node20_cards :
    (node20.reg 0).card = 17094983041 ∧ (node20.reg 1).card = 11946050735 ∧ (node20.reg 2).card = 3586796148 ∧ (node20.reg 3).card = 2611747486 ∧
    (node20.reg 4).card = 1089225536 ∧ (node20.reg 5).card = 1089225536 ∧ (node20.reg 6).card = 1089225536 := by
  have hc := hSys_cards node3 node19 node0 (node3_frame.trans node19_frame.symm)
    sideCode3.code sideCode3.safeSub sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat)
  have hsc := sideCode3_cards
  rcases node3_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node19_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node20] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node21 : ColoredSys 5 :=
  hSys node4 node20 node0 (node4_frame.trans node20_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
lemma node21_frame : SameFrame node21 node17 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node21_cards :
    (node21.reg 0).card = 6235129209959 ∧ (node21.reg 1).card = 4090556626190 ∧ (node21.reg 2).card = 1486831895458 ∧ (node21.reg 3).card = 1083512966655 ∧
    (node21.reg 4).card = 446844487240 ∧ (node21.reg 5).card = 446844487240 ∧ (node21.reg 6).card = 446844487240 := by
  have hc := hSys_cards node4 node20 node0 (node4_frame.trans node20_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node20_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node21] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node22 : ColoredSys 6 :=
  hSys node17 node21 node0 (node17_frame.trans node21_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
lemma node22_frame : SameFrame node22 node18 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node22_cards :
    (node22.reg 0).card = 2278627390226881 ∧ (node22.reg 1).card = 1414817889044015 ∧ (node22.reg 2).card = 596089208654628 ∧ (node22.reg 3).card = 434631845571598 ∧
    (node22.reg 4).card = 177038271018336 ∧ (node22.reg 5).card = 177038271018336 ∧ (node22.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node17 node21 node0 (node17_frame.trans node21_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
  have hsc := sideCode5_cards
  rcases node17_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node21_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node22] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node23 : ColoredSys 7 :=
  hSys node18 node22 node0 (node18_frame.trans node22_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
lemma node23_frame : SameFrame node23 node23 := SameFrame.refl _
private lemma node23_cards :
    (node23.reg 0).card = 833960677483100519 ∧ (node23.reg 1).card = 493468043570231630 ∧ (node23.reg 2).card = 233905789612120002 ∧ (node23.reg 3).card = 170618232123334015 ∧
    (node23.reg 4).card = 68586882807477224 ∧ (node23.reg 5).card = 68586882807477224 ∧ (node23.reg 6).card = 68586882807477224 := by
  have hc := hSys_cards node18 node22 node0 (node18_frame.trans node22_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
  have hsc := sideCode6_cards
  rcases node18_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node22_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node23] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node24 : ColoredSys 7 := flipSys node23
lemma node24_frame : SameFrame node24 node24 := SameFrame.refl _
private lemma node24_cards :
    (node24.reg 0).card = 833960677483100519 ∧ (node24.reg 1).card = 493468043570231630 ∧ (node24.reg 2).card = 170618232123334015 ∧ (node24.reg 3).card = 233905789612120002 ∧
    (node24.reg 4).card = 68586882807477224 ∧ (node24.reg 5).card = 68586882807477224 ∧ (node24.reg 6).card = 68586882807477224 := by
  rcases node23_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node25 : ColoredSys 7 := prodSys node18 node0
lemma node25_flat : IsFlat reg5N reg5AD node25 := isFlat_prod node18_flat node0_flat
lemma node25_frame : SameFrame node25 node23 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node25_cards :
    (node25.reg 0).card = 833960677483100519 ∧ (node25.reg 1).card = 510930333819330838 ∧ (node25.reg 2).card = 222907369124300978 ∧ (node25.reg 3).card = 162893846667758407 ∧
    (node25.reg 4).card = 68586882807477224 ∧ (node25.reg 5).card = 68586882807477224 ∧ (node25.reg 6).card = 68586882807477224 := by
  have hc := hSys_cards node18 node18 node0 (SameFrame.refl node18)
    (ownCode node18) (ownSep node18) (ownCode node18) (ownSep node18)
    (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18)
    (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18)
  have ho1 := ownCode_card node18; have ho2 := ownSep_card node18
  rcases node18_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node25, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node26 : ColoredSys 8 := prodSys node25 node0
lemma node26_flat : IsFlat reg5N reg5AD node26 := isFlat_prod node25_flat node0_flat
lemma node26_frame : SameFrame node26 node26 := SameFrame.refl _
private lemma node26_cards :
    (node26.reg 0).card = 305564702669106036481 ∧ (node26.reg 1).card = 181880622200467202161 ∧ (node26.reg 2).card = 85060361537327516704 ∧ (node26.reg 3).card = 62159494969585492976 ∧
    (node26.reg 4).card = 26172418934562312832 ∧ (node26.reg 5).card = 26172418934562312832 ∧ (node26.reg 6).card = 26172418934562312832 := by
  have hc := hSys_cards node25 node25 node0 (SameFrame.refl node25)
    (ownCode node25) (ownSep node25) (ownCode node25) (ownSep node25)
    (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25)
    (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25)
  have ho1 := ownCode_card node25; have ho2 := ownSep_card node25
  rcases node25_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node26, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node27 : ColoredSys 9 := prodSys node26 node0
lemma node27_flat : IsFlat reg5N reg5AD node27 := isFlat_prod node26_flat node0_flat
lemma node27_frame : SameFrame node27 node27 := SameFrame.refl _
private lemma node27_cards :
    (node27.reg 0).card = 112053245962319675251559 ∧ (node27.reg 1).card = 65190453891361524531442 ∧ (node27.reg 2).card = 32118332592231607634874 ∧ (node27.reg 3).card = 23471089202015405579331 ∧
    (node27.reg 4).card = 9882563874532802349192 ∧ (node27.reg 5).card = 9882563874532802349192 ∧ (node27.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node26 node26 node0 (SameFrame.refl node26)
    (ownCode node26) (ownSep node26) (ownCode node26) (ownSep node26)
    (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26)
    (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26)
  have ho1 := ownCode_card node26; have ho2 := ownSep_card node26
  rcases node26_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node27, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node28 : ColoredSys 5 :=
  hSys node4 node9 node0 (node4_frame.trans node9_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
lemma node28_frame : SameFrame node28 node17 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node28_cards :
    (node28.reg 0).card = 6235129209959 ∧ (node28.reg 1).card = 4087664672062 ∧ (node28.reg 2).card = 1486831895458 ∧ (node28.reg 3).card = 1086531000527 ∧
    (node28.reg 4).card = 446844487240 ∧ (node28.reg 5).card = 446844487240 ∧ (node28.reg 6).card = 446844487240 := by
  have hc := hSys_cards node4 node9 node0 (node4_frame.trans node9_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node9_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node28] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node29 : ColoredSys 6 :=
  hSys node17 node28 node0 (node17_frame.trans node28_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
lemma node29_frame : SameFrame node29 node18 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node29_cards :
    (node29.reg 0).card = 2278627390226881 ∧ (node29.reg 1).card = 1413886679814799 ∧ (node29.reg 2).card = 596089208654628 ∧ (node29.reg 3).card = 435603652478382 ∧
    (node29.reg 4).card = 177038271018336 ∧ (node29.reg 5).card = 177038271018336 ∧ (node29.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node17 node28 node0 (node17_frame.trans node28_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
  have hsc := sideCode5_cards
  rcases node17_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node28_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node29] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node30 : ColoredSys 7 :=
  hSys node18 node29 node0 (node18_frame.trans node29_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
lemma node30_frame : SameFrame node30 node23 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node30_cards :
    (node30.reg 0).card = 833960677483100519 ∧ (node30.reg 1).card = 493168194198424078 ∧ (node30.reg 2).card = 233905789612120002 ∧ (node30.reg 3).card = 170931153947318463 ∧
    (node30.reg 4).card = 68586882807477224 ∧ (node30.reg 5).card = 68586882807477224 ∧ (node30.reg 6).card = 68586882807477224 := by
  have hc := hSys_cards node18 node29 node0 (node18_frame.trans node29_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
  have hsc := sideCode6_cards
  rcases node18_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node29_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node30] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node31 : ColoredSys 8 :=
  hSys node25 node30 node0 (node25_frame.trans node30_frame.symm)
    sideCode7.code sideCode7.safeSub sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat)
lemma node31_frame : SameFrame node31 node26 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node31_cards :
    (node31.reg 0).card = 305564702669106036481 ∧ (node31.reg 1).card = 173203934856257341111 ∧ (node31.reg 2).card = 90468593642948053780 ∧ (node31.reg 3).card = 66111664585231270070 ∧
    (node31.reg 4).card = 26172418934562312832 ∧ (node31.reg 5).card = 26172418934562312832 ∧ (node31.reg 6).card = 26172418934562312832 := by
  have hc := hSys_cards node25 node30 node0 (node25_frame.trans node30_frame.symm)
    sideCode7.code sideCode7.safeSub sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat)
  have hsc := sideCode7_cards
  rcases node25_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node30_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node31] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node32 : ColoredSys 9 :=
  hSys node26 node31 node0 (node26_frame.trans node31_frame.symm)
    sideCode8.code sideCode8.safeSub sideCode8.code sideCode8.safeSub
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat)
lemma node32_frame : SameFrame node32 node27 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node32_cards :
    (node32.reg 0).card = 112053245962319675251559 ∧ (node32.reg 1).card = 61169891365391803961302 ∧ (node32.reg 2).card = 34640176746350764684914 ∧ (node32.reg 3).card = 25313975314640943423591 ∧
    (node32.reg 4).card = 9882563874532802349192 ∧ (node32.reg 5).card = 9882563874532802349192 ∧ (node32.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node26 node31 node0 (node26_frame.trans node31_frame.symm)
    sideCode8.code sideCode8.safeSub sideCode8.code sideCode8.safeSub
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat)
  have hsc := sideCode8_cards
  rcases node26_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node31_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node32] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node33 : ColoredSys 11 :=
  hSys node27 node32 node15 (node27_frame.trans node32_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat)
lemma node33_frame : SameFrame node33 node33 := SameFrame.refl _
private lemma node33_cards :
    (node33.reg 0).card = 15095006132130513456436466279 ∧ (node33.reg 1).card = 7755387612564178664544626698 ∧ (node33.reg 2).card = 4959530841430940896165535946 ∧ (node33.reg 3).card = 3624272537968764501044045499 ∧
    (node33.reg 4).card = 1380537163061282577916726312 ∧ (node33.reg 5).card = 1380537163061282577916726312 ∧ (node33.reg 6).card = 1380537163061282577916726312 := by
  have hc := hSys_cards node27 node32 node15 (node27_frame.trans node32_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat)
  have hsc := sideCode9_cards
  rcases node27_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node32_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node33] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node34 : ColoredSys 11 := flipSys node33
lemma node34_frame : SameFrame node34 node34 := SameFrame.refl _
private lemma node34_cards :
    (node34.reg 0).card = 15095006132130513456436466279 ∧ (node34.reg 1).card = 7755387612564178664544626698 ∧ (node34.reg 2).card = 3624272537968764501044045499 ∧ (node34.reg 3).card = 4959530841430940896165535946 ∧
    (node34.reg 4).card = 1380537163061282577916726312 ∧ (node34.reg 5).card = 1380537163061282577916726312 ∧ (node34.reg 6).card = 1380537163061282577916726312 := by
  rcases node33_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node35 : ColoredSys 4 :=
  hSys node3 node19 node0 (node3_frame.trans node19_frame.symm)
    sideCode3.code sideCode3.safeSub (ownCode node3) (ownSep node3)
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3)
lemma node35_frame : SameFrame node35 node4 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node35_cards :
    (node35.reg 0).card = 17094983041 ∧ (node35.reg 1).card = 11969649685 ∧ (node35.reg 2).card = 3586796148 ∧ (node35.reg 3).card = 2586910648 ∧
    (node35.reg 4).card = 1089225536 ∧ (node35.reg 5).card = 1089225536 ∧ (node35.reg 6).card = 1089225536 := by
  have hc := hSys_cards node3 node19 node0 (node3_frame.trans node19_frame.symm)
    sideCode3.code sideCode3.safeSub (ownCode node3) (ownSep node3)
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3)
  have ho1 := ownCode_card node3; have ho2 := ownSep_card node3
  have hsc := sideCode3_cards
  rcases node3_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node19_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node35] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node36 : ColoredSys 5 :=
  hSys node4 node35 node0 (node4_frame.trans node35_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
lemma node36_frame : SameFrame node36 node17 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node36_cards :
    (node36.reg 0).card = 6235129209959 ∧ (node36.reg 1).card = 4098155488090 ∧ (node36.reg 2).card = 1486831895458 ∧ (node36.reg 3).card = 1075515504819 ∧
    (node36.reg 4).card = 446844487240 ∧ (node36.reg 5).card = 446844487240 ∧ (node36.reg 6).card = 446844487240 := by
  have hc := hSys_cards node4 node35 node0 (node4_frame.trans node35_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node35_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node36] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node37 : ColoredSys 6 :=
  hSys node17 node36 node0 (node17_frame.trans node36_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
lemma node37_frame : SameFrame node37 node18 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node37_cards :
    (node37.reg 0).card = 2278627390226881 ∧ (node37.reg 1).card = 1417264722575815 ∧ (node37.reg 2).card = 596089208654628 ∧ (node37.reg 3).card = 432056662860406 ∧
    (node37.reg 4).card = 177038271018336 ∧ (node37.reg 5).card = 177038271018336 ∧ (node37.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node17 node36 node0 (node17_frame.trans node36_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
  have hsc := sideCode5_cards
  rcases node17_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node36_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node37] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node38 : ColoredSys 7 :=
  hSys node18 node37 node0 (node18_frame.trans node37_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
lemma node38_frame : SameFrame node38 node23 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node38_cards :
    (node38.reg 0).card = 833960677483100519 ∧ (node38.reg 1).card = 494255923967471230 ∧ (node38.reg 2).card = 233905789612120002 ∧ (node38.reg 3).card = 169789023290330191 ∧
    (node38.reg 4).card = 68586882807477224 ∧ (node38.reg 5).card = 68586882807477224 ∧ (node38.reg 6).card = 68586882807477224 := by
  have hc := hSys_cards node18 node37 node0 (node18_frame.trans node37_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
  have hsc := sideCode6_cards
  rcases node18_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node37_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node38] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node39 : ColoredSys 8 :=
  hSys node25 node38 node0 (node25_frame.trans node38_frame.symm)
    sideCode7.code sideCode7.safeSub sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat)
lemma node39_frame : SameFrame node39 node26 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node39_cards :
    (node39.reg 0).card = 305564702669106036481 ∧ (node39.reg 1).card = 173554183841890524055 ∧ (node39.reg 2).card = 90468593642948053780 ∧ (node39.reg 3).card = 65743898513681046486 ∧
    (node39.reg 4).card = 26172418934562312832 ∧ (node39.reg 5).card = 26172418934562312832 ∧ (node39.reg 6).card = 26172418934562312832 := by
  have hc := hSys_cards node25 node38 node0 (node25_frame.trans node38_frame.symm)
    sideCode7.code sideCode7.safeSub sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat)
  have hsc := sideCode7_cards
  rcases node25_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node38_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node39] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node40 : ColoredSys 9 :=
  hSys node26 node39 node0 (node26_frame.trans node39_frame.symm)
    sideCode8.code sideCode8.safeSub sideCode8.code sideCode8.safeSub
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat)
lemma node40_frame : SameFrame node40 node27 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node40_cards :
    (node40.reg 0).card = 112053245962319675251559 ∧ (node40.reg 1).card = 61282671538765688869270 ∧ (node40.reg 2).card = 34640176746350764684914 ∧ (node40.reg 3).card = 25195554639601771429543 ∧
    (node40.reg 4).card = 9882563874532802349192 ∧ (node40.reg 5).card = 9882563874532802349192 ∧ (node40.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node26 node39 node0 (node26_frame.trans node39_frame.symm)
    sideCode8.code sideCode8.safeSub sideCode8.code sideCode8.safeSub
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat)
  have hsc := sideCode8_cards
  rcases node26_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node39_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node40] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node41 : ColoredSys 11 :=
  hSys node27 node40 node15 (node27_frame.trans node40_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat)
lemma node41_frame : SameFrame node41 node33 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node41_cards :
    (node41.reg 0).card = 15095006132130513456436466279 ∧ (node41.reg 1).card = 7767309491911358664281016010 ∧ (node41.reg 2).card = 4959530841430940896165535946 ∧ (node41.reg 3).card = 3611754406831048668725225467 ∧
    (node41.reg 4).card = 1380537163061282577916726312 ∧ (node41.reg 5).card = 1380537163061282577916726312 ∧ (node41.reg 6).card = 1380537163061282577916726312 := by
  have hc := hSys_cards node27 node40 node15 (node27_frame.trans node40_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat)
  have hsc := sideCode9_cards
  rcases node27_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node40_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node41] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node42 : ColoredSys 11 := flipSys node41
lemma node42_frame : SameFrame node42 node34 :=
  flipSys_sameFrame (node41_frame.trans node33_frame.symm)
private lemma node42_cards :
    (node42.reg 0).card = 15095006132130513456436466279 ∧ (node42.reg 1).card = 7767309491911358664281016010 ∧ (node42.reg 2).card = 3611754406831048668725225467 ∧ (node42.reg 3).card = 4959530841430940896165535946 ∧
    (node42.reg 4).card = 1380537163061282577916726312 ∧ (node42.reg 5).card = 1380537163061282577916726312 ∧ (node42.reg 6).card = 1380537163061282577916726312 := by
  rcases node41_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node43 : ColoredSys 2 := prodSys node0 node1
lemma node43_flat : IsFlat reg5N reg5AD node43 := isFlat_prod node0_flat node1_flat
lemma node43_frame : SameFrame node43 node43 := SameFrame.refl _
private lemma node43_cards :
    (node43.reg 0).card = 129601 ∧ (node43.reg 1).card = 105709 ∧ (node43.reg 2).card = 12236 ∧ (node43.reg 3).card = 16744 ∧
    (node43.reg 4).card = 5152 ∧ (node43.reg 5).card = 5152 ∧ (node43.reg 6).card = 5152 := by
  have hc := hSys_cards node0 node0 node1 (SameFrame.refl node0)
    (ownCode node0) (ownSep node0) (ownCode node0) (ownSep node0)
    (ownCode_indep node0) (ownSep_subset node0) (ownSep_sep_N node0)
    (ownCode_indep node0) (ownSep_subset node0) (ownSep_sep_N node0)
  have ho1 := ownCode_card node0; have ho2 := ownSep_card node0
  rcases node0_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node43, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node44 : ColoredSys 3 := prodSys node43 node1
lemma node44_flat : IsFlat reg5N reg5AD node44 := isFlat_prod node43_flat node1_flat
lemma node44_frame : SameFrame node44 node44 := SameFrame.refl _
private lemma node44_cards :
    (node44.reg 0).card = 46990439 ∧ (node44.reg 1).card = 35342398 ∧ (node44.reg 2).card = 5948463 ∧ (node44.reg 3).card = 8140002 ∧
    (node44.reg 4).card = 2504616 ∧ (node44.reg 5).card = 2504616 ∧ (node44.reg 6).card = 2504616 := by
  have hc := hSys_cards node43 node43 node1 (SameFrame.refl node43)
    (ownCode node43) (ownSep node43) (ownCode node43) (ownSep node43)
    (ownCode_indep node43) (ownSep_subset node43) (ownSep_sep_N node43)
    (ownCode_indep node43) (ownSep_subset node43) (ownSep_sep_N node43)
  have ho1 := ownCode_card node43; have ho2 := ownSep_card node43
  rcases node43_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node44, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node45 : ColoredSys 3 :=
  hSys node43 node43 node1 (SameFrame.refl node43)
    sideCode2.code sideCode2.safeSub sideCode2.code sideCode2.safeSub
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node43_flat) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node43_flat)
lemma node45_frame : SameFrame node45 node44 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node45_cards :
    (node45.reg 0).card = 46990439 ∧ (node45.reg 1).card = 35276338 ∧ (node45.reg 2).card = 5977571 ∧ (node45.reg 3).card = 8179834 ∧
    (node45.reg 4).card = 2504616 ∧ (node45.reg 5).card = 2504616 ∧ (node45.reg 6).card = 2504616 := by
  have hc := hSys_cards node43 node43 node1 (SameFrame.refl node43)
    sideCode2.code sideCode2.safeSub sideCode2.code sideCode2.safeSub
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node43_flat) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node43_flat)
  have hsc := sideCode2_cards
  rcases node43_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node45] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node46 : ColoredSys 4 :=
  hSys node44 node45 node1 (node44_frame.trans node45_frame.symm)
    sideCode3.code sideCode3.safeSub sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node44_flat) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node44_flat)
lemma node46_frame : SameFrame node46 node46 := SameFrame.refl _
private lemma node46_cards :
    (node46.reg 0).card = 17094983041 ∧ (node46.reg 1).card = 11937069511 ∧ (node46.reg 2).card = 2621120262 ∧ (node46.reg 3).card = 3586796148 ∧
    (node46.reg 4).card = 1089225536 ∧ (node46.reg 5).card = 1089225536 ∧ (node46.reg 6).card = 1089225536 := by
  have hc := hSys_cards node44 node45 node1 (node44_frame.trans node45_frame.symm)
    sideCode3.code sideCode3.safeSub sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node44_flat) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node44_flat)
  have hsc := sideCode3_cards
  rcases node44_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node45_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node46] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node47 : ColoredSys 2 := prodSys node0 node0
lemma node47_flat : IsFlat reg5N reg5AD node47 := isFlat_prod node0_flat node0_flat
lemma node47_frame : SameFrame node47 node47 := SameFrame.refl _
private lemma node47_cards :
    (node47.reg 0).card = 129601 ∧ (node47.reg 1).card = 105709 ∧ (node47.reg 2).card = 14490 ∧ (node47.reg 3).card = 14490 ∧
    (node47.reg 4).card = 5152 ∧ (node47.reg 5).card = 5152 ∧ (node47.reg 6).card = 5152 := by
  have hc := hSys_cards node0 node0 node0 (SameFrame.refl node0)
    (ownCode node0) (ownSep node0) (ownCode node0) (ownSep node0)
    (ownCode_indep node0) (ownSep_subset node0) (ownSep_sep_N node0)
    (ownCode_indep node0) (ownSep_subset node0) (ownSep_sep_N node0)
  have ho1 := ownCode_card node0; have ho2 := ownSep_card node0
  rcases node0_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  dsimp only [node47, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6] at hc
  exact hc

noncomputable def node48 : ColoredSys 3 := prodSys node47 node0
lemma node48_flat : IsFlat reg5N reg5AD node48 := isFlat_prod node47_flat node0_flat
lemma node48_frame : SameFrame node48 node48 := SameFrame.refl _
private lemma node48_cards :
    (node48.reg 0).card = 46990439 ∧ (node48.reg 1).card = 35342398 ∧ (node48.reg 2).card = 7414214 ∧ (node48.reg 3).card = 6674251 ∧
    (node48.reg 4).card = 2504616 ∧ (node48.reg 5).card = 2504616 ∧ (node48.reg 6).card = 2504616 := by
  have hc := hSys_cards node47 node47 node0 (SameFrame.refl node47)
    (ownCode node47) (ownSep node47) (ownCode node47) (ownSep node47)
    (ownCode_indep node47) (ownSep_subset node47) (ownSep_sep_N node47)
    (ownCode_indep node47) (ownSep_subset node47) (ownSep_sep_N node47)
  have ho1 := ownCode_card node47; have ho2 := ownSep_card node47
  rcases node47_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node48, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node49 : ColoredSys 3 :=
  hSys node47 node47 node0 (SameFrame.refl node47)
    sideCode2.code sideCode2.safeSub sideCode2.code sideCode2.safeSub
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node47_flat) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node47_flat)
lemma node49_frame : SameFrame node49 node48 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node49_cards :
    (node49.reg 0).card = 46990439 ∧ (node49.reg 1).card = 35276338 ∧ (node49.reg 2).card = 7454046 ∧ (node49.reg 3).card = 6703359 ∧
    (node49.reg 4).card = 2504616 ∧ (node49.reg 5).card = 2504616 ∧ (node49.reg 6).card = 2504616 := by
  have hc := hSys_cards node47 node47 node0 (SameFrame.refl node47)
    sideCode2.code sideCode2.safeSub sideCode2.code sideCode2.safeSub
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node47_flat) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node47_flat)
  have hsc := sideCode2_cards
  rcases node47_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node49] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node50 : ColoredSys 4 :=
  hSys node48 node49 node0 (node48_frame.trans node49_frame.symm)
    sideCode3.code sideCode3.safeSub sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node48_flat) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node48_flat)
lemma node50_frame : SameFrame node50 node50 := SameFrame.refl _
private lemma node50_cards :
    (node50.reg 0).card = 17094983041 ∧ (node50.reg 1).card = 11937069511 ∧ (node50.reg 2).card = 3353092412 ∧ (node50.reg 3).card = 2854823998 ∧
    (node50.reg 4).card = 1089225536 ∧ (node50.reg 5).card = 1089225536 ∧ (node50.reg 6).card = 1089225536 := by
  have hc := hSys_cards node48 node49 node0 (node48_frame.trans node49_frame.symm)
    sideCode3.code sideCode3.safeSub sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node48_flat) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node48_flat)
  have hsc := sideCode3_cards
  rcases node48_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node49_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node50] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node51 : ColoredSys 4 := prodSys node44 node1
lemma node51_flat : IsFlat reg5N reg5AD node51 := isFlat_prod node44_flat node1_flat
lemma node51_frame : SameFrame node51 node46 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node51_cards :
    (node51.reg 0).card = 17094983041 ∧ (node51.reg 1).card = 12014233081 ∧ (node51.reg 2).card = 2586910648 ∧ (node51.reg 3).card = 3539982992 ∧
    (node51.reg 4).card = 1089225536 ∧ (node51.reg 5).card = 1089225536 ∧ (node51.reg 6).card = 1089225536 := by
  have hc := hSys_cards node44 node44 node1 (SameFrame.refl node44)
    (ownCode node44) (ownSep node44) (ownCode node44) (ownSep node44)
    (ownCode_indep node44) (ownSep_subset node44) (ownSep_sep_N node44)
    (ownCode_indep node44) (ownSep_subset node44) (ownSep_sep_N node44)
  have ho1 := ownCode_card node44; have ho2 := ownSep_card node44
  rcases node44_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node1_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node51, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node52 : ColoredSys 8 :=
  hSys node46 node51 node50 (node46_frame.trans node51_frame.symm)
    (ownCode node46) (ownSep node46) (ownCode node46) (ownSep node46)
    (ownCode_indep node46) (ownSep_subset node46) (ownSep_sep_N node46) (ownCode_indep node46) (ownSep_subset node46) (ownSep_sep_N node46)
lemma node52_frame : SameFrame node52 node52 := SameFrame.refl _
private lemma node52_cards :
    (node52.reg 0).card = 305762087330328499201 ∧ (node52.reg 1).card = 181952961562799981491 ∧ (node52.reg 2).card = 64958364729718978106 ∧ (node52.reg 3).card = 82283120242112407444 ∧
    (node52.reg 4).card = 26004321872776465792 ∧ (node52.reg 5).card = 26004321872776465792 ∧ (node52.reg 6).card = 26004321872776465792 := by
  have hc := hSys_cards node46 node51 node50 (node46_frame.trans node51_frame.symm)
    (ownCode node46) (ownSep node46) (ownCode node46) (ownSep node46)
    (ownCode_indep node46) (ownSep_subset node46) (ownSep_sep_N node46) (ownCode_indep node46) (ownSep_subset node46) (ownSep_sep_N node46)
  have ho1 := ownCode_card node46; have ho2 := ownSep_card node46
  rcases node46_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node51_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node50_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node52] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node53 : ColoredSys 4 := prodSys node48 node0
lemma node53_flat : IsFlat reg5N reg5AD node53 := isFlat_prod node48_flat node0_flat
lemma node53_frame : SameFrame node53 node50 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node53_cards :
    (node53.reg 0).card = 17094983041 ∧ (node53.reg 1).card = 12014233081 ∧ (node53.reg 2).card = 3306279256 ∧ (node53.reg 3).card = 2820614384 ∧
    (node53.reg 4).card = 1089225536 ∧ (node53.reg 5).card = 1089225536 ∧ (node53.reg 6).card = 1089225536 := by
  have hc := hSys_cards node48 node48 node0 (SameFrame.refl node48)
    (ownCode node48) (ownSep node48) (ownCode node48) (ownSep node48)
    (ownCode_indep node48) (ownSep_subset node48) (ownSep_sep_N node48)
    (ownCode_indep node48) (ownSep_subset node48) (ownSep_sep_N node48)
  have ho1 := ownCode_card node48; have ho2 := ownSep_card node48
  rcases node48_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node53, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node54 : ColoredSys 5 := prodSys node53 node0
lemma node54_flat : IsFlat reg5N reg5AD node54 := isFlat_prod node53_flat node0_flat
lemma node54_frame : SameFrame node54 node54 := SameFrame.refl _
private lemma node54_cards :
    (node54.reg 0).card = 6235129209959 ∧ (node54.reg 1).card = 4144293265882 ∧ (node54.reg 2).card = 1376991980538 ∧ (node54.reg 3).card = 1136508260187 ∧
    (node54.reg 4).card = 446844487240 ∧ (node54.reg 5).card = 446844487240 ∧ (node54.reg 6).card = 446844487240 := by
  have hc := hSys_cards node53 node53 node0 (SameFrame.refl node53)
    (ownCode node53) (ownSep node53) (ownCode node53) (ownSep node53)
    (ownCode_indep node53) (ownSep_subset node53) (ownSep_sep_N node53)
    (ownCode_indep node53) (ownSep_subset node53) (ownSep_sep_N node53)
  have ho1 := ownCode_card node53; have ho2 := ownSep_card node53
  rcases node53_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node54, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node55 : ColoredSys 6 := prodSys node54 node0
lemma node55_flat : IsFlat reg5N reg5AD node55 := isFlat_prod node54_flat node0_flat
lemma node55_frame : SameFrame node55 node55 := SameFrame.refl _
private lemma node55_cards :
    (node55.reg 0).card = 2278627390226881 ∧ (node55.reg 1).card = 1447569942446629 ∧ (node55.reg 2).card = 551143042646168 ∧ (node55.reg 3).card = 444697231831972 ∧
    (node55.reg 4).card = 177038271018336 ∧ (node55.reg 5).card = 177038271018336 ∧ (node55.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node54 node54 node0 (SameFrame.refl node54)
    (ownCode node54) (ownSep node54) (ownCode node54) (ownSep node54)
    (ownCode_indep node54) (ownSep_subset node54) (ownSep_sep_N node54)
    (ownCode_indep node54) (ownSep_subset node54) (ownSep_sep_N node54)
  have ho1 := ownCode_card node54; have ho2 := ownSep_card node54
  rcases node54_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node55, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node56 : ColoredSys 5 :=
  hSys node53 node50 node0 (node53_frame.trans node50_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node53_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node53_flat)
lemma node56_frame : SameFrame node56 node54 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node56_cards :
    (node56.reg 0).card = 6235129209959 ∧ (node56.reg 1).card = 4087664672062 ∧ (node56.reg 2).card = 1411579292466 ∧ (node56.reg 3).card = 1161783603519 ∧
    (node56.reg 4).card = 446844487240 ∧ (node56.reg 5).card = 446844487240 ∧ (node56.reg 6).card = 446844487240 := by
  have hc := hSys_cards node53 node50 node0 (node53_frame.trans node50_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node53_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node53_flat)
  have hsc := sideCode4_cards
  rcases node53_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node50_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node56] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node57 : ColoredSys 6 :=
  hSys node54 node56 node0 (node54_frame.trans node56_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node54_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node54_flat)
lemma node57_frame : SameFrame node57 node55 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node57_cards :
    (node57.reg 0).card = 2278627390226881 ∧ (node57.reg 1).card = 1413886679814799 ∧ (node57.reg 2).card = 571857870491204 ∧ (node57.reg 3).card = 459834990641806 ∧
    (node57.reg 4).card = 177038271018336 ∧ (node57.reg 5).card = 177038271018336 ∧ (node57.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node54 node56 node0 (node54_frame.trans node56_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node54_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node54_flat)
  have hsc := sideCode5_cards
  rcases node54_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node56_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node57] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node58 : ColoredSys 8 :=
  hSys node55 node57 node2 (node55_frame.trans node57_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node55_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node55_flat)
lemma node58_frame : SameFrame node58 node58 := SameFrame.refl _
private lemma node58_cards :
    (node58.reg 0).card = 305573526589016759041 ∧ (node58.reg 1).card = 173866011080492454691 ∧ (node58.reg 2).card = 80199928566690655232 ∧ (node58.reg 3).card = 75634198515667052638 ∧
    (node58.reg 4).card = 26172418934562312832 ∧ (node58.reg 5).card = 26172418934562312832 ∧ (node58.reg 6).card = 26172418934562312832 := by
  have hc := hSys_cards node55 node57 node2 (node55_frame.trans node57_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node55_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node55_flat)
  have hsc := sideCode6_cards
  rcases node55_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node57_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node2_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node58] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node59 : ColoredSys 8 := prodSys node55 node2
lemma node59_flat : IsFlat reg5N reg5AD node59 := isFlat_prod node55_flat node2_flat
lemma node59_frame : SameFrame node59 node58 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node59_cards :
    (node59.reg 0).card = 305573526589016759041 ∧ (node59.reg 1).card = 181880622200467202161 ∧ (node59.reg 2).card = 75973245710860725556 ∧ (node59.reg 3).card = 71246610796052284124 ∧
    (node59.reg 4).card = 26172418934562312832 ∧ (node59.reg 5).card = 26172418934562312832 ∧ (node59.reg 6).card = 26172418934562312832 := by
  have hc := hSys_cards node55 node55 node2 (SameFrame.refl node55)
    (ownCode node55) (ownSep node55) (ownCode node55) (ownSep node55)
    (ownCode_indep node55) (ownSep_subset node55) (ownSep_sep_N node55)
    (ownCode_indep node55) (ownSep_subset node55) (ownSep_sep_N node55)
  have ho1 := ownCode_card node55; have ho2 := ownSep_card node55
  rcases node55_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node2_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node59, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node60 : ColoredSys 16 :=
  hSys node58 node59 node58 (node58_frame.trans node59_frame.symm)
    (ownCode node58) (ownSep node58) (ownCode node58) (ownSep node58)
    (ownCode_indep node58) (ownSep_subset node58) (ownSep_sep_N node58) (ownCode_indep node58) (ownSep_subset node58) (ownSep_sep_N node58)
lemma node60_frame : SameFrame node60 node60 := SameFrame.refl _
private lemma node60_cards :
    (node60.reg 0).card = 101532292268651109373721354104222272015361 ∧ (node60.reg 1).card = 55907133438353704539773395785576089724151 ∧ (node60.reg 2).card = 26359381577774620510505660860533442808054 ∧ (node60.reg 3).card = 26331405690944900592006962975592990718996 ∧
    (node60.reg 4).card = 9100988160959803216556161223091855789824 ∧ (node60.reg 5).card = 9100988160959803216556161223091855789824 ∧ (node60.reg 6).card = 9100988160959803216556161223091855789824 := by
  have hc := hSys_cards node58 node59 node58 (node58_frame.trans node59_frame.symm)
    (ownCode node58) (ownSep node58) (ownCode node58) (ownSep node58)
    (ownCode_indep node58) (ownSep_subset node58) (ownSep_sep_N node58) (ownCode_indep node58) (ownSep_subset node58) (ownSep_sep_N node58)
  have ho1 := ownCode_card node58; have ho2 := ownSep_card node58
  rcases node58_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node59_cards with ⟨_, s1, s2, s3, _, _, _⟩
  dsimp only [node60] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3] at hc
  exact hc

noncomputable def node61 : ColoredSys 11 := prodSys node27 node15
lemma node61_flat : IsFlat reg5N reg5AD node61 := isFlat_prod node27_flat node15_flat
lemma node61_frame : SameFrame node61 node33 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node61_cards :
    (node61.reg 0).card = 15095006132130513456436466279 ∧ (node61.reg 1).card = 8502199133999213839641863278 ∧ (node61.reg 2).card = 4486745779949168378229360514 ∧ (node61.reg 3).card = 3278775762270546122552224991 ∧
    (node61.reg 4).card = 1380537163061282577916726312 ∧ (node61.reg 5).card = 1380537163061282577916726312 ∧ (node61.reg 6).card = 1380537163061282577916726312 := by
  have hc := hSys_cards node27 node27 node15 (SameFrame.refl node27)
    (ownCode node27) (ownSep node27) (ownCode node27) (ownSep node27)
    (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27)
    (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27)
  have ho1 := ownCode_card node27; have ho2 := ownSep_card node27
  rcases node27_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node61, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node62 : ColoredSys 11 := flipSys node61
lemma node62_flat : IsFlat reg5N reg5AD node62 := isFlat_flip node61_flat
lemma node62_frame : SameFrame node62 node34 :=
  flipSys_sameFrame (node61_frame.trans node33_frame.symm)
private lemma node62_cards :
    (node62.reg 0).card = 15095006132130513456436466279 ∧ (node62.reg 1).card = 8502199133999213839641863278 ∧ (node62.reg 2).card = 3278775762270546122552224991 ∧ (node62.reg 3).card = 4486745779949168378229360514 ∧
    (node62.reg 4).card = 1380537163061282577916726312 ∧ (node62.reg 5).card = 1380537163061282577916726312 ∧ (node62.reg 6).card = 1380537163061282577916726312 := by
  rcases node61_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node63 : ColoredSys 5 :=
  hSys node4 node4 node0 (SameFrame.refl node4)
    (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
lemma node63_frame : SameFrame node63 node17 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node63_cards :
    (node63.reg 0).card = 6235129209959 ∧ (node63.reg 1).card = 4130874231186 ∧ (node63.reg 2).card = 1452244583530 ∧ (node63.reg 3).card = 1075515504819 ∧
    (node63.reg 4).card = 446844487240 ∧ (node63.reg 5).card = 446844487240 ∧ (node63.reg 6).card = 446844487240 := by
  have hc := hSys_cards node4 node4 node0 (SameFrame.refl node4)
    (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
  have ho1 := ownCode_card node4; have ho2 := ownSep_card node4
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node63] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node64 : ColoredSys 6 :=
  hSys node17 node63 node0 (node17_frame.trans node63_frame.symm)
    (ownCode node17) (ownSep node17) sideCode5.code sideCode5.safeSub
    (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
lemma node64_frame : SameFrame node64 node18 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node64_cards :
    (node64.reg 0).card = 2278627390226881 ∧ (node64.reg 1).card = 1436726163207539 ∧ (node64.reg 2).card = 575374380809592 ∧ (node64.reg 3).card = 432056662860406 ∧
    (node64.reg 4).card = 177038271018336 ∧ (node64.reg 5).card = 177038271018336 ∧ (node64.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node17 node63 node0 (node17_frame.trans node63_frame.symm)
    (ownCode node17) (ownSep node17) sideCode5.code sideCode5.safeSub
    (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
  have ho1 := ownCode_card node17; have ho2 := ownSep_card node17
  have hsc := sideCode5_cards
  rcases node17_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node63_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node64] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node65 : ColoredSys 7 :=
  hSys node18 node64 node0 (node18_frame.trans node64_frame.symm)
    (ownCode node18) (ownSep node18) sideCode6.code sideCode6.safeSub
    (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
lemma node65_frame : SameFrame node65 node23 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node65_cards :
    (node65.reg 0).card = 833960677483100519 ∧ (node65.reg 1).card = 504518493526217358 ∧ (node65.reg 2).card = 222907369124300978 ∧ (node65.reg 3).card = 169789023290330191 ∧
    (node65.reg 4).card = 68586882807477224 ∧ (node65.reg 5).card = 68586882807477224 ∧ (node65.reg 6).card = 68586882807477224 := by
  have hc := hSys_cards node18 node64 node0 (node18_frame.trans node64_frame.symm)
    (ownCode node18) (ownSep node18) sideCode6.code sideCode6.safeSub
    (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
  have ho1 := ownCode_card node18; have ho2 := ownSep_card node18
  have hsc := sideCode6_cards
  rcases node18_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node64_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node65] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node66 : ColoredSys 8 :=
  hSys node25 node65 node0 (node25_frame.trans node65_frame.symm)
    (ownCode node25) (ownSep node25) sideCode7.code sideCode7.safeSub
    (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat)
lemma node66_frame : SameFrame node66 node26 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node66_cards :
    (node66.reg 0).card = 305564702669106036481 ∧ (node66.reg 1).card = 178567380974100665995 ∧ (node66.reg 2).card = 85060361537327516704 ∧ (node66.reg 3).card = 65743898513681046486 ∧
    (node66.reg 4).card = 26172418934562312832 ∧ (node66.reg 5).card = 26172418934562312832 ∧ (node66.reg 6).card = 26172418934562312832 := by
  have hc := hSys_cards node25 node65 node0 (node25_frame.trans node65_frame.symm)
    (ownCode node25) (ownSep node25) sideCode7.code sideCode7.safeSub
    (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat)
  have ho1 := ownCode_card node25; have ho2 := ownSep_card node25
  have hsc := sideCode7_cards
  rcases node25_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node65_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node66] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node67 : ColoredSys 9 :=
  hSys node26 node66 node0 (node26_frame.trans node66_frame.symm)
    (ownCode node26) (ownSep node26) sideCode8.code sideCode8.safeSub
    (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat)
lemma node67_frame : SameFrame node67 node27 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node67_cards :
    (node67.reg 0).card = 112053245962319675251559 ∧ (node67.reg 1).card = 63605663220437082976462 ∧ (node67.reg 2).card = 32118332592231607634874 ∧ (node67.reg 3).card = 25195554639601771429543 ∧
    (node67.reg 4).card = 9882563874532802349192 ∧ (node67.reg 5).card = 9882563874532802349192 ∧ (node67.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node26 node66 node0 (node26_frame.trans node66_frame.symm)
    (ownCode node26) (ownSep node26) sideCode8.code sideCode8.safeSub
    (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat)
  have ho1 := ownCode_card node26; have ho2 := ownSep_card node26
  have hsc := sideCode8_cards
  rcases node26_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node66_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node67] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node68 : ColoredSys 11 :=
  hSys node27 node67 node15 (node27_frame.trans node67_frame.symm)
    (ownCode node27) (ownSep node27) sideCode9.code sideCode9.safeSub
    (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat)
lemma node68_frame : SameFrame node68 node33 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node68_cards :
    (node68.reg 0).card = 15095006132130513456436466279 ∧ (node68.reg 1).card = 8198800593184934543226086034 ∧ (node68.reg 2).card = 4486745779949168378229360514 ∧ (node68.reg 3).card = 3611754406831048668725225467 ∧
    (node68.reg 4).card = 1380537163061282577916726312 ∧ (node68.reg 5).card = 1380537163061282577916726312 ∧ (node68.reg 6).card = 1380537163061282577916726312 := by
  have hc := hSys_cards node27 node67 node15 (node27_frame.trans node67_frame.symm)
    (ownCode node27) (ownSep node27) sideCode9.code sideCode9.safeSub
    (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat)
  have ho1 := ownCode_card node27; have ho2 := ownSep_card node27
  have hsc := sideCode9_cards
  rcases node27_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node67_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node68] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node69 : ColoredSys 11 := flipSys node68
lemma node69_frame : SameFrame node69 node34 :=
  flipSys_sameFrame (node68_frame.trans node33_frame.symm)
private lemma node69_cards :
    (node69.reg 0).card = 15095006132130513456436466279 ∧ (node69.reg 1).card = 8198800593184934543226086034 ∧ (node69.reg 2).card = 3611754406831048668725225467 ∧ (node69.reg 3).card = 4486745779949168378229360514 ∧
    (node69.reg 4).card = 1380537163061282577916726312 ∧ (node69.reg 5).card = 1380537163061282577916726312 ∧ (node69.reg 6).card = 1380537163061282577916726312 := by
  rcases node68_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node70 : ColoredSys 5 :=
  hSys node4 node35 node0 (node4_frame.trans node35_frame.symm)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4)
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
lemma node70_frame : SameFrame node70 node17 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node70_cards :
    (node70.reg 0).card = 6235129209959 ∧ (node70.reg 1).card = 4111574522786 ∧ (node70.reg 2).card = 1486831895458 ∧ (node70.reg 3).card = 1061255657195 ∧
    (node70.reg 4).card = 446844487240 ∧ (node70.reg 5).card = 446844487240 ∧ (node70.reg 6).card = 446844487240 := by
  have hc := hSys_cards node4 node35 node0 (node4_frame.trans node35_frame.symm)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4)
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
  have ho1 := ownCode_card node4; have ho2 := ownSep_card node4
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node35_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node70] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node71 : ColoredSys 6 :=
  hSys node17 node70 node0 (node17_frame.trans node70_frame.symm)
    sideCode5.code sideCode5.safeSub (ownCode node17) (ownSep node17)
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17)
lemma node71_frame : SameFrame node71 node18 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node71_cards :
    (node71.reg 0).card = 2278627390226881 ∧ (node71.reg 1).card = 1428108501814905 ∧ (node71.reg 2).card = 596089208654628 ∧ (node71.reg 3).card = 420465893668548 ∧
    (node71.reg 4).card = 177038271018336 ∧ (node71.reg 5).card = 177038271018336 ∧ (node71.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node17 node70 node0 (node17_frame.trans node70_frame.symm)
    sideCode5.code sideCode5.safeSub (ownCode node17) (ownSep node17)
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17)
  have ho1 := ownCode_card node17; have ho2 := ownSep_card node17
  have hsc := sideCode5_cards
  rcases node17_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node70_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node71] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node72 : ColoredSys 7 :=
  hSys node18 node71 node0 (node18_frame.trans node71_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node18) (ownSep node18)
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18)
lemma node72_frame : SameFrame node72 node23 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node72_cards :
    (node72.reg 0).card = 833960677483100519 ∧ (node72.reg 1).card = 500667764260584710 ∧ (node72.reg 2).card = 233905789612120002 ∧ (node72.reg 3).card = 162893846667758407 ∧
    (node72.reg 4).card = 68586882807477224 ∧ (node72.reg 5).card = 68586882807477224 ∧ (node72.reg 6).card = 68586882807477224 := by
  have hc := hSys_cards node18 node71 node0 (node18_frame.trans node71_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node18) (ownSep node18)
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18)
  have ho1 := ownCode_card node18; have ho2 := ownSep_card node18
  have hsc := sideCode6_cards
  rcases node18_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node71_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node72] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node73 : ColoredSys 8 :=
  hSys node25 node72 node0 (node25_frame.trans node72_frame.symm)
    sideCode7.code sideCode7.safeSub (ownCode node25) (ownSep node25)
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25)
lemma node73_frame : SameFrame node73 node26 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node73_cards :
    (node73.reg 0).card = 305564702669106036481 ∧ (node73.reg 1).card = 176867425068257060221 ∧ (node73.reg 2).card = 90468593642948053780 ∧ (node73.reg 3).card = 62159494969585492976 ∧
    (node73.reg 4).card = 26172418934562312832 ∧ (node73.reg 5).card = 26172418934562312832 ∧ (node73.reg 6).card = 26172418934562312832 := by
  have hc := hSys_cards node25 node72 node0 (node25_frame.trans node72_frame.symm)
    sideCode7.code sideCode7.safeSub (ownCode node25) (ownSep node25)
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25)
  have ho1 := ownCode_card node25; have ho2 := ownSep_card node25
  have hsc := sideCode7_cards
  rcases node25_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node72_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node73] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node74 : ColoredSys 9 :=
  hSys node26 node73 node0 (node26_frame.trans node73_frame.symm)
    sideCode8.code sideCode8.safeSub (ownCode node26) (ownSep node26)
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26)
lemma node74_frame : SameFrame node74 node27 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node74_cards :
    (node74.reg 0).card = 112053245962319675251559 ∧ (node74.reg 1).card = 62867462209690130424250 ∧ (node74.reg 2).card = 34640176746350764684914 ∧ (node74.reg 3).card = 23471089202015405579331 ∧
    (node74.reg 4).card = 9882563874532802349192 ∧ (node74.reg 5).card = 9882563874532802349192 ∧ (node74.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node26 node73 node0 (node26_frame.trans node73_frame.symm)
    sideCode8.code sideCode8.safeSub (ownCode node26) (ownSep node26)
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26)
  have ho1 := ownCode_card node26; have ho2 := ownSep_card node26
  have hsc := sideCode8_cards
  rcases node26_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node73_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node74] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node75 : ColoredSys 11 :=
  hSys node27 node74 node15 (node27_frame.trans node74_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node27) (ownSep node27)
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27)
lemma node75_frame : SameFrame node75 node33 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node75_cards :
    (node75.reg 0).card = 15095006132130513456436466279 ∧ (node75.reg 1).card = 8070708032725637960696793254 ∧ (node75.reg 2).card = 4959530841430940896165535946 ∧ (node75.reg 3).card = 3278775762270546122552224991 ∧
    (node75.reg 4).card = 1380537163061282577916726312 ∧ (node75.reg 5).card = 1380537163061282577916726312 ∧ (node75.reg 6).card = 1380537163061282577916726312 := by
  have hc := hSys_cards node27 node74 node15 (node27_frame.trans node74_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node27) (ownSep node27)
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27)
  have ho1 := ownCode_card node27; have ho2 := ownSep_card node27
  have hsc := sideCode9_cards
  rcases node27_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node74_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node75] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node76 : ColoredSys 11 := flipSys node75
lemma node76_frame : SameFrame node76 node34 :=
  flipSys_sameFrame (node75_frame.trans node33_frame.symm)
private lemma node76_cards :
    (node76.reg 0).card = 15095006132130513456436466279 ∧ (node76.reg 1).card = 8070708032725637960696793254 ∧ (node76.reg 2).card = 3278775762270546122552224991 ∧ (node76.reg 3).card = 4959530841430940896165535946 ∧
    (node76.reg 4).card = 1380537163061282577916726312 ∧ (node76.reg 5).card = 1380537163061282577916726312 ∧ (node76.reg 6).card = 1380537163061282577916726312 := by
  rcases node75_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node77 : ColoredSys 3 :=
  hSys node2 node2 node0 (SameFrame.refl node2)
    (ownCode node2) (ownSep node2) sideCode2.code sideCode2.safeSub
    (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat)
lemma node77_frame : SameFrame node77 node3 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node77_cards :
    (node77.reg 0).card = 46990439 ∧ (node77.reg 1).card = 35314506 ∧ (node77.reg 2).card = 8140002 ∧ (node77.reg 3).card = 5977571 ∧
    (node77.reg 4).card = 2504616 ∧ (node77.reg 5).card = 2504616 ∧ (node77.reg 6).card = 2504616 := by
  have hc := hSys_cards node2 node2 node0 (SameFrame.refl node2)
    (ownCode node2) (ownSep node2) sideCode2.code sideCode2.safeSub
    (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat)
  have ho1 := ownCode_card node2; have ho2 := ownSep_card node2
  have hsc := sideCode2_cards
  rcases node2_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node77] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node78 : ColoredSys 4 :=
  hSys node3 node77 node0 (node3_frame.trans node77_frame.symm)
    (ownCode node3) (ownSep node3) sideCode3.code sideCode3.safeSub
    (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat)
lemma node78_frame : SameFrame node78 node4 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node78_cards :
    (node78.reg 0).card = 17094983041 ∧ (node78.reg 1).card = 11981652907 ∧ (node78.reg 2).card = 3539982992 ∧ (node78.reg 3).card = 2621120262 ∧
    (node78.reg 4).card = 1089225536 ∧ (node78.reg 5).card = 1089225536 ∧ (node78.reg 6).card = 1089225536 := by
  have hc := hSys_cards node3 node77 node0 (node3_frame.trans node77_frame.symm)
    (ownCode node3) (ownSep node3) sideCode3.code sideCode3.safeSub
    (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat)
  have ho1 := ownCode_card node3; have ho2 := ownSep_card node3
  have hsc := sideCode3_cards
  rcases node3_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node77_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node78] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node79 : ColoredSys 5 :=
  hSys node4 node78 node0 (node4_frame.trans node78_frame.symm)
    (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
lemma node79_frame : SameFrame node79 node17 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node79_cards :
    (node79.reg 0).card = 6235129209959 ∧ (node79.reg 1).card = 4120383415158 ∧ (node79.reg 2).card = 1452244583530 ∧ (node79.reg 3).card = 1086531000527 ∧
    (node79.reg 4).card = 446844487240 ∧ (node79.reg 5).card = 446844487240 ∧ (node79.reg 6).card = 446844487240 := by
  have hc := hSys_cards node4 node78 node0 (node4_frame.trans node78_frame.symm)
    (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
  have ho1 := ownCode_card node4; have ho2 := ownSep_card node4
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node78_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node79] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node80 : ColoredSys 6 :=
  hSys node17 node79 node0 (node17_frame.trans node79_frame.symm)
    (ownCode node17) (ownSep node17) sideCode5.code sideCode5.safeSub
    (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
lemma node80_frame : SameFrame node80 node18 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node80_cards :
    (node80.reg 0).card = 2278627390226881 ∧ (node80.reg 1).card = 1433348120446523 ∧ (node80.reg 2).card = 575374380809592 ∧ (node80.reg 3).card = 435603652478382 ∧
    (node80.reg 4).card = 177038271018336 ∧ (node80.reg 5).card = 177038271018336 ∧ (node80.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node17 node79 node0 (node17_frame.trans node79_frame.symm)
    (ownCode node17) (ownSep node17) sideCode5.code sideCode5.safeSub
    (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat)
  have ho1 := ownCode_card node17; have ho2 := ownSep_card node17
  have hsc := sideCode5_cards
  rcases node17_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node79_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node80] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node81 : ColoredSys 7 :=
  hSys node18 node80 node0 (node18_frame.trans node80_frame.symm)
    (ownCode node18) (ownSep node18) sideCode6.code sideCode6.safeSub
    (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
lemma node81_frame : SameFrame node81 node23 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node81_cards :
    (node81.reg 0).card = 833960677483100519 ∧ (node81.reg 1).card = 503430763757170206 ∧ (node81.reg 2).card = 222907369124300978 ∧ (node81.reg 3).card = 170931153947318463 ∧
    (node81.reg 4).card = 68586882807477224 ∧ (node81.reg 5).card = 68586882807477224 ∧ (node81.reg 6).card = 68586882807477224 := by
  have hc := hSys_cards node18 node80 node0 (node18_frame.trans node80_frame.symm)
    (ownCode node18) (ownSep node18) sideCode6.code sideCode6.safeSub
    (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat)
  have ho1 := ownCode_card node18; have ho2 := ownSep_card node18
  have hsc := sideCode6_cards
  rcases node18_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node80_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node81] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node82 : ColoredSys 8 :=
  hSys node25 node81 node0 (node25_frame.trans node81_frame.symm)
    (ownCode node25) (ownSep node25) sideCode7.code sideCode7.safeSub
    (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat)
lemma node82_frame : SameFrame node82 node26 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node82_cards :
    (node82.reg 0).card = 305564702669106036481 ∧ (node82.reg 1).card = 178217131988467483051 ∧ (node82.reg 2).card = 85060361537327516704 ∧ (node82.reg 3).card = 66111664585231270070 ∧
    (node82.reg 4).card = 26172418934562312832 ∧ (node82.reg 5).card = 26172418934562312832 ∧ (node82.reg 6).card = 26172418934562312832 := by
  have hc := hSys_cards node25 node81 node0 (node25_frame.trans node81_frame.symm)
    (ownCode node25) (ownSep node25) sideCode7.code sideCode7.safeSub
    (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat)
  have ho1 := ownCode_card node25; have ho2 := ownSep_card node25
  have hsc := sideCode7_cards
  rcases node25_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node81_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node82] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node83 : ColoredSys 9 :=
  hSys node26 node82 node0 (node26_frame.trans node82_frame.symm)
    (ownCode node26) (ownSep node26) sideCode8.code sideCode8.safeSub
    (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat)
lemma node83_frame : SameFrame node83 node27 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node83_cards :
    (node83.reg 0).card = 112053245962319675251559 ∧ (node83.reg 1).card = 63492883047063198068494 ∧ (node83.reg 2).card = 32118332592231607634874 ∧ (node83.reg 3).card = 25313975314640943423591 ∧
    (node83.reg 4).card = 9882563874532802349192 ∧ (node83.reg 5).card = 9882563874532802349192 ∧ (node83.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node26 node82 node0 (node26_frame.trans node82_frame.symm)
    (ownCode node26) (ownSep node26) sideCode8.code sideCode8.safeSub
    (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat)
  have ho1 := ownCode_card node26; have ho2 := ownSep_card node26
  have hsc := sideCode8_cards
  rcases node26_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node82_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node0_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node83] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node84 : ColoredSys 11 :=
  hSys node27 node83 node15 (node27_frame.trans node83_frame.symm)
    (ownCode node27) (ownSep node27) sideCode9.code sideCode9.safeSub
    (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat)
lemma node84_frame : SameFrame node84 node33 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node84_cards :
    (node84.reg 0).card = 15095006132130513456436466279 ∧ (node84.reg 1).card = 8186878713837754543489696722 ∧ (node84.reg 2).card = 4486745779949168378229360514 ∧ (node84.reg 3).card = 3624272537968764501044045499 ∧
    (node84.reg 4).card = 1380537163061282577916726312 ∧ (node84.reg 5).card = 1380537163061282577916726312 ∧ (node84.reg 6).card = 1380537163061282577916726312 := by
  have hc := hSys_cards node27 node83 node15 (node27_frame.trans node83_frame.symm)
    (ownCode node27) (ownSep node27) sideCode9.code sideCode9.safeSub
    (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat)
  have ho1 := ownCode_card node27; have ho2 := ownSep_card node27
  have hsc := sideCode9_cards
  rcases node27_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node83_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node84] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node85 : ColoredSys 11 := flipSys node84
lemma node85_frame : SameFrame node85 node34 :=
  flipSys_sameFrame (node84_frame.trans node33_frame.symm)
private lemma node85_cards :
    (node85.reg 0).card = 15095006132130513456436466279 ∧ (node85.reg 1).card = 8186878713837754543489696722 ∧ (node85.reg 2).card = 3624272537968764501044045499 ∧ (node85.reg 3).card = 4486745779949168378229360514 ∧
    (node85.reg 4).card = 1380537163061282577916726312 ∧ (node85.reg 5).card = 1380537163061282577916726312 ∧ (node85.reg 6).card = 1380537163061282577916726312 := by
  rcases node84_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node86 : ColoredSys 6 := prodSys node4 node15
lemma node86_flat : IsFlat reg5N reg5AD node86 := isFlat_prod node4_flat node15_flat
lemma node86_frame : SameFrame node86 node86 := SameFrame.refl _
private lemma node86_cards :
    (node86.reg 0).card = 2278658409163201 ∧ (node86.reg 1).card = 1447569942446629 ∧ (node86.reg 2).card = 575374380809592 ∧ (node86.reg 3).card = 420465893668548 ∧
    (node86.reg 4).card = 177038271018336 ∧ (node86.reg 5).card = 177038271018336 ∧ (node86.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node4 node4 node15 (SameFrame.refl node4)
    (ownCode node4) (ownSep node4) (ownCode node4) (ownSep node4)
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
  have ho1 := ownCode_card node4; have ho2 := ownSep_card node4
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node86, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node87 : ColoredSys 9 := prodSys node86 node16
lemma node87_flat : IsFlat reg5N reg5AD node87 := isFlat_prod node86_flat node16_flat
lemma node87_frame : SameFrame node87 node87 := SameFrame.refl _
private lemma node87_cards :
    (node87.reg 0).card = 112063553947425119823719 ∧ (node87.reg 1).card = 65190453891361524531442 ∧ (node87.reg 2).card = 32118332592231607634874 ∧ (node87.reg 3).card = 23471089202015405579331 ∧
    (node87.reg 4).card = 9882563874532802349192 ∧ (node87.reg 5).card = 9882563874532802349192 ∧ (node87.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node86 node86 node16 (SameFrame.refl node86)
    (ownCode node86) (ownSep node86) (ownCode node86) (ownSep node86)
    (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86)
    (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86)
  have ho1 := ownCode_card node86; have ho2 := ownSep_card node86
  rcases node86_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node16_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node87, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node88 : ColoredSys 16 := prodSys node87 node24
lemma node88_frame : SameFrame node88 node88 := SameFrame.refl _
private lemma node88_cards :
    (node88.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node88.reg 1).card = 54656662211382864912874755037799306621945 ∧ (node88.reg 2).card = 31097795339657956015406406787383971967504 ∧ (node88.reg 3).card = 22704912463242755107097646915373746039160 ∧
    (node88.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node88.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node88.reg 6).card = 9347939481836610463190253396204270219968 := by
  have hc := hSys_cards node87 node87 node24 (SameFrame.refl node87)
    (ownCode node87) (ownSep node87) (ownCode node87) (ownSep node87)
    (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87)
    (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87)
  have ho1 := ownCode_card node87; have ho2 := ownSep_card node87
  rcases node87_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node24_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node88, prodSys] at hc ⊢
  simp only [ho1, ho2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node89 : ColoredSys 16 := flipSys node88
lemma node89_frame : SameFrame node89 node89 := SameFrame.refl _
private lemma node89_cards :
    (node89.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node89.reg 1).card = 54656662211382864912874755037799306621945 ∧ (node89.reg 2).card = 22704912463242755107097646915373746039160 ∧ (node89.reg 3).card = 31097795339657956015406406787383971967504 ∧
    (node89.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node89.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node89.reg 6).card = 9347939481836610463190253396204270219968 := by
  rcases node88_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node90 : ColoredSys 16 :=
  hSys node87 node87 node24 (SameFrame.refl node87)
    (ownCode node87) (ownSep node87) sideCode9.code sideCode9.safeSub
    (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat)
lemma node90_frame : SameFrame node90 node88 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node90_cards :
    (node90.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node90.reg 1).card = 52762070513243279719622099461371835081935 ∧ (node90.reg 2).card = 31097795339657956015406406787383971967504 ∧ (node90.reg 3).card = 24806086974361038967552300381083039629730 ∧
    (node90.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node90.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node90.reg 6).card = 9347939481836610463190253396204270219968 := by
  have hc := hSys_cards node87 node87 node24 (SameFrame.refl node87)
    (ownCode node87) (ownSep node87) sideCode9.code sideCode9.safeSub
    (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat)
  have ho1 := ownCode_card node87; have ho2 := ownSep_card node87
  have hsc := sideCode9_cards
  rcases node87_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node24_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node90] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node91 : ColoredSys 16 := flipSys node90
lemma node91_frame : SameFrame node91 node89 :=
  flipSys_sameFrame (node90_frame.trans node88_frame.symm)
private lemma node91_cards :
    (node91.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node91.reg 1).card = 52762070513243279719622099461371835081935 ∧ (node91.reg 2).card = 24806086974361038967552300381083039629730 ∧ (node91.reg 3).card = 31097795339657956015406406787383971967504 ∧
    (node91.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node91.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node91.reg 6).card = 9347939481836610463190253396204270219968 := by
  rcases node90_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node92 : ColoredSys 6 :=
  hSys node4 node78 node15 (node4_frame.trans node78_frame.symm)
    (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
lemma node92_frame : SameFrame node92 node86 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node92_cards :
    (node92.reg 0).card = 2278658409163201 ∧ (node92.reg 1).card = 1435484066489039 ∧ (node92.reg 2).card = 575374380809592 ∧ (node92.reg 3).card = 433265499624730 ∧
    (node92.reg 4).card = 177038271018336 ∧ (node92.reg 5).card = 177038271018336 ∧ (node92.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node4 node78 node15 (node4_frame.trans node78_frame.symm)
    (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
  have ho1 := ownCode_card node4; have ho2 := ownSep_card node4
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node78_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node92] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node93 : ColoredSys 9 :=
  hSys node86 node92 node16 (node86_frame.trans node92_frame.symm)
    (ownCode node86) (ownSep node86) sideCode6.code sideCode6.safeSub
    (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat)
lemma node93_frame : SameFrame node93 node87 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node93_cards :
    (node93.reg 0).card = 112063553947425119823719 ∧ (node93.reg 1).card = 63849080324696037390122 ∧ (node93.reg 2).card = 32118332592231607634874 ∧ (node93.reg 3).card = 24913704536124923487883 ∧
    (node93.reg 4).card = 9882563874532802349192 ∧ (node93.reg 5).card = 9882563874532802349192 ∧ (node93.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node86 node92 node16 (node86_frame.trans node92_frame.symm)
    (ownCode node86) (ownSep node86) sideCode6.code sideCode6.safeSub
    (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat)
  have ho1 := ownCode_card node86; have ho2 := ownSep_card node86
  have hsc := sideCode6_cards
  rcases node86_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node92_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node16_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node93] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node94 : ColoredSys 16 :=
  hSys node87 node93 node24 (node87_frame.trans node93_frame.symm)
    (ownCode node87) (ownSep node87) sideCode9.code sideCode9.safeSub
    (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat)
lemma node94_frame : SameFrame node94 node88 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node94_cards :
    (node94.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node94.reg 1).card = 52100145523604038108994680227272891130335 ∧ (node94.reg 2).card = 31097795339657956015406406787383971967504 ∧ (node94.reg 3).card = 25517971540908478810991173780326837529490 ∧
    (node94.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node94.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node94.reg 6).card = 9347939481836610463190253396204270219968 := by
  have hc := hSys_cards node87 node93 node24 (node87_frame.trans node93_frame.symm)
    (ownCode node87) (ownSep node87) sideCode9.code sideCode9.safeSub
    (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat)
  have ho1 := ownCode_card node87; have ho2 := ownSep_card node87
  have hsc := sideCode9_cards
  rcases node87_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node93_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node24_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node94] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node95 : ColoredSys 16 := flipSys node94
lemma node95_frame : SameFrame node95 node89 :=
  flipSys_sameFrame (node94_frame.trans node88_frame.symm)
private lemma node95_cards :
    (node95.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node95.reg 1).card = 52100145523604038108994680227272891130335 ∧ (node95.reg 2).card = 25517971540908478810991173780326837529490 ∧ (node95.reg 3).card = 31097795339657956015406406787383971967504 ∧
    (node95.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node95.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node95.reg 6).card = 9347939481836610463190253396204270219968 := by
  rcases node94_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node96 : ColoredSys 6 :=
  hSys node4 node35 node15 (node4_frame.trans node35_frame.symm)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4)
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
lemma node96_frame : SameFrame node96 node86 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node96_cards :
    (node96.reg 0).card = 2278658409163201 ∧ (node96.reg 1).card = 1431031375346769 ∧ (node96.reg 2).card = 592889631065420 ∧ (node96.reg 3).card = 420465893668548 ∧
    (node96.reg 4).card = 177038271018336 ∧ (node96.reg 5).card = 177038271018336 ∧ (node96.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node4 node35 node15 (node4_frame.trans node35_frame.symm)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4)
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4)
  have ho1 := ownCode_card node4; have ho2 := ownSep_card node4
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node35_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node96] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node97 : ColoredSys 9 :=
  hSys node86 node96 node16 (node86_frame.trans node96_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node86) (ownSep node86)
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86)
lemma node97_frame : SameFrame node97 node87 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node97_cards :
    (node97.reg 0).card = 112063553947425119823719 ∧ (node97.reg 1).card = 63354890063292963180162 ∧ (node97.reg 2).card = 34092437786276211088682 ∧ (node97.reg 3).card = 23471089202015405579331 ∧
    (node97.reg 4).card = 9882563874532802349192 ∧ (node97.reg 5).card = 9882563874532802349192 ∧ (node97.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node86 node96 node16 (node86_frame.trans node96_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node86) (ownSep node86)
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86)
  have ho1 := ownCode_card node86; have ho2 := ownSep_card node86
  have hsc := sideCode6_cards
  rcases node86_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node96_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node16_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node97] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node98 : ColoredSys 16 :=
  hSys node87 node97 node24 (node87_frame.trans node97_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node87) (ownSep node87)
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87)
lemma node98_frame : SameFrame node98 node88 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node98_cards :
    (node98.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node98.reg 1).card = 51153516006198192960442279064850751477677 ∧ (node98.reg 2).card = 34952518022912388581589240579299829821020 ∧ (node98.reg 3).card = 22704912463242755107097646915373746039160 ∧
    (node98.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node98.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node98.reg 6).card = 9347939481836610463190253396204270219968 := by
  have hc := hSys_cards node87 node97 node24 (node87_frame.trans node97_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node87) (ownSep node87)
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87)
  have ho1 := ownCode_card node87; have ho2 := ownSep_card node87
  have hsc := sideCode9_cards
  rcases node87_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node97_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node24_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node98] at hc ⊢
  simp only [ho1, ho2, hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node99 : ColoredSys 16 := flipSys node98
lemma node99_frame : SameFrame node99 node89 :=
  flipSys_sameFrame (node98_frame.trans node88_frame.symm)
private lemma node99_cards :
    (node99.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node99.reg 1).card = 51153516006198192960442279064850751477677 ∧ (node99.reg 2).card = 22704912463242755107097646915373746039160 ∧ (node99.reg 3).card = 34952518022912388581589240579299829821020 ∧
    (node99.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node99.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node99.reg 6).card = 9347939481836610463190253396204270219968 := by
  rcases node98_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node100 : ColoredSys 16 :=
  hSys node87 node97 node24 (node87_frame.trans node97_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat)
lemma node100_frame : SameFrame node100 node88 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node100_cards :
    (node100.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node100.reg 1).card = 49258924308058607767189623488423279937667 ∧ (node100.reg 2).card = 34952518022912388581589240579299829821020 ∧ (node100.reg 3).card = 24806086974361038967552300381083039629730 ∧
    (node100.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node100.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node100.reg 6).card = 9347939481836610463190253396204270219968 := by
  have hc := hSys_cards node87 node97 node24 (node87_frame.trans node97_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat)
  have hsc := sideCode9_cards
  rcases node87_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node97_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node24_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node100] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node101 : ColoredSys 16 := flipSys node100
lemma node101_frame : SameFrame node101 node89 :=
  flipSys_sameFrame (node100_frame.trans node88_frame.symm)
private lemma node101_cards :
    (node101.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node101.reg 1).card = 49258924308058607767189623488423279937667 ∧ (node101.reg 2).card = 24806086974361038967552300381083039629730 ∧ (node101.reg 3).card = 34952518022912388581589240579299829821020 ∧
    (node101.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node101.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node101.reg 6).card = 9347939481836610463190253396204270219968 := by
  rcases node100_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

noncomputable def node102 : ColoredSys 6 :=
  hSys node4 node9 node15 (node4_frame.trans node9_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
lemma node102_frame : SameFrame node102 node86 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node102_cards :
    (node102.reg 0).card = 2278658409163201 ∧ (node102.reg 1).card = 1418945499389179 ∧ (node102.reg 2).card = 592889631065420 ∧ (node102.reg 3).card = 433265499624730 ∧
    (node102.reg 4).card = 177038271018336 ∧ (node102.reg 5).card = 177038271018336 ∧ (node102.reg 6).card = 177038271018336 := by
  have hc := hSys_cards node4 node9 node15 (node4_frame.trans node9_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat)
  have hsc := sideCode4_cards
  rcases node4_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node9_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node15_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node102] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node103 : ColoredSys 9 :=
  hSys node86 node102 node16 (node86_frame.trans node102_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat)
lemma node103_frame : SameFrame node103 node87 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node103_cards :
    (node103.reg 0).card = 112063553947425119823719 ∧ (node103.reg 1).card = 62013516496627476038842 ∧ (node103.reg 2).card = 34092437786276211088682 ∧ (node103.reg 3).card = 24913704536124923487883 ∧
    (node103.reg 4).card = 9882563874532802349192 ∧ (node103.reg 5).card = 9882563874532802349192 ∧ (node103.reg 6).card = 9882563874532802349192 := by
  have hc := hSys_cards node86 node102 node16 (node86_frame.trans node102_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat)
  have hsc := sideCode6_cards
  rcases node86_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node102_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node16_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node103] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node104 : ColoredSys 16 :=
  hSys node87 node103 node24 (node87_frame.trans node103_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat)
lemma node104_frame : SameFrame node104 node88 := ⟨rfl, rfl, rfl, rfl⟩
private lemma node104_cards :
    (node104.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node104.reg 1).card = 48596999318419366156562204254324335986067 ∧ (node104.reg 2).card = 34952518022912388581589240579299829821020 ∧ (node104.reg 3).card = 25517971540908478810991173780326837529490 ∧
    (node104.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node104.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node104.reg 6).card = 9347939481836610463190253396204270219968 := by
  have hc := hSys_cards node87 node103 node24 (node87_frame.trans node103_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat)
  have hsc := sideCode9_cards
  rcases node87_cards with ⟨l0, l1, l2, l3, l4, l5, l6⟩
  rcases node103_cards with ⟨_, s1, s2, s3, _, _, _⟩
  rcases node24_cards with ⟨r0, r1, r2, r3, r4, r5, r6⟩
  dsimp only [node104] at hc ⊢
  simp only [hsc.1, hsc.2, l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, r0, r1, r2, r3, r4, r5, r6] at hc
  exact hc

noncomputable def node105 : ColoredSys 16 := flipSys node104
lemma node105_frame : SameFrame node105 node89 :=
  flipSys_sameFrame (node104_frame.trans node88_frame.symm)
private lemma node105_cards :
    (node105.reg 0).card = 101267037012679596578816815884558701281345 ∧ (node105.reg 1).card = 48596999318419366156562204254324335986067 ∧ (node105.reg 2).card = 25517971540908478810991173780326837529490 ∧ (node105.reg 3).card = 34952518022912388581589240579299829821020 ∧
    (node105.reg 4).card = 9347939481836610463190253396204270219968 ∧ (node105.reg 5).card = 9347939481836610463190253396204270219968 ∧ (node105.reg 6).card = 9347939481836610463190253396204270219968 := by
  rcases node104_cards with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h0, h1, h3, h2, h4, h6, h5⟩

private lemma nsep_8_1_19_2 : Sep5 3 (node8.reg 1) (node19.reg 2) :=
  hSys_sep_cross_NA node2 node2 node2 node0 (SameFrame.refl node2) (SameFrame.refl node2)
    sideCode2.code sideCode2.safeSub sideCode2.code sideCode2.safeSub (ownCode node2) (ownSep node2)
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) (node2.sep 1 2 rfl)
private lemma nsep_19_1_3_3 : Sep5 3 (node19.reg 1) (node3.reg 3) :=
  hSys_sep_cross_ND node2 node2 node2 node0 (SameFrame.refl node2) (SameFrame.refl node2)
    sideCode2.code sideCode2.safeSub (ownCode node2) (ownSep node2) (ownCode node2) (ownSep node2)
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) (node2.sep 1 3 rfl)
private lemma nsep_19_2_3_3 : Sep5 3 (node19.reg 2) (node3.reg 3) :=
  hSys_sep_cross_AD node2 node2 node2 node0 (SameFrame.refl node2) (SameFrame.refl node2)
    sideCode2.code sideCode2.safeSub (ownCode node2) (ownSep node2) (ownCode node2) (ownSep node2) (ownCode node2) (ownSep node2)
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) (node2.sep 2 3 rfl)
private lemma nsep_9_1_35_2 : Sep5 4 (node9.reg 1) (node35.reg 2) :=
  hSys_sep_cross_NA node3 node8 node19 node0 (node3_frame.trans node8_frame.symm) (node3_frame.trans node19_frame.symm)
    sideCode3.code sideCode3.safeSub sideCode3.code sideCode3.safeSub (ownCode node3) (ownSep node3)
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) (nsep_8_1_19_2)
private lemma nsep_35_1_4_3 : Sep5 4 (node35.reg 1) (node4.reg 3) :=
  hSys_sep_cross_ND node3 node19 node3 node0 (node3_frame.trans node19_frame.symm) (SameFrame.refl node3)
    sideCode3.code sideCode3.safeSub (ownCode node3) (ownSep node3) (ownCode node3) (ownSep node3)
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) (nsep_19_1_3_3)
private lemma nsep_35_2_4_3 : Sep5 4 (node35.reg 2) (node4.reg 3) :=
  hSys_sep_cross_AD node3 node19 node3 node0 (node3_frame.trans node19_frame.symm) (SameFrame.refl node3)
    sideCode3.code sideCode3.safeSub (ownCode node3) (ownSep node3) (ownCode node3) (ownSep node3) (ownCode node3) (ownSep node3)
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) (nsep_19_2_3_3)
private lemma nsep_36_1_63_3 : Sep5 5 (node36.reg 1) (node63.reg 3) :=
  hSys_sep_cross_ND node4 node35 node4 node0 (node4_frame.trans node35_frame.symm) (SameFrame.refl node4)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (nsep_35_1_4_3)
private lemma nsep_37_1_64_3 : Sep5 6 (node37.reg 1) (node64.reg 3) :=
  hSys_sep_cross_ND node17 node36 node63 node0 (node17_frame.trans node36_frame.symm) (node17_frame.trans node63_frame.symm)
    sideCode5.code sideCode5.safeSub (ownCode node17) (ownSep node17) sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (nsep_36_1_63_3)
private lemma nsep_38_1_65_3 : Sep5 7 (node38.reg 1) (node65.reg 3) :=
  hSys_sep_cross_ND node18 node37 node64 node0 (node18_frame.trans node37_frame.symm) (node18_frame.trans node64_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node18) (ownSep node18) sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (nsep_37_1_64_3)
private lemma nsep_39_1_66_3 : Sep5 8 (node39.reg 1) (node66.reg 3) :=
  hSys_sep_cross_ND node25 node38 node65 node0 (node25_frame.trans node38_frame.symm) (node25_frame.trans node65_frame.symm)
    sideCode7.code sideCode7.safeSub (ownCode node25) (ownSep node25) sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (nsep_38_1_65_3)
private lemma nsep_40_1_67_3 : Sep5 9 (node40.reg 1) (node67.reg 3) :=
  hSys_sep_cross_ND node26 node39 node66 node0 (node26_frame.trans node39_frame.symm) (node26_frame.trans node66_frame.symm)
    sideCode8.code sideCode8.safeSub (ownCode node26) (ownSep node26) sideCode8.code sideCode8.safeSub
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (nsep_39_1_66_3)
private lemma nsep_41_1_68_3 : Sep5 11 (node41.reg 1) (node68.reg 3) :=
  hSys_sep_cross_ND node27 node40 node67 node15 (node27_frame.trans node40_frame.symm) (node27_frame.trans node67_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node27) (ownSep node27) sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (nsep_40_1_67_3)
private lemma nsep_42_1_69_2 : Sep5 11 (node42.reg 1) (node69.reg 2) :=
  flipSys_sep_cross (nsep_41_1_68_3)
private lemma nsep_28_1_70_2 : Sep5 5 (node28.reg 1) (node70.reg 2) :=
  hSys_sep_cross_NA node4 node9 node35 node0 (node4_frame.trans node9_frame.symm) (node4_frame.trans node35_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4)
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (nsep_9_1_35_2)
private lemma nsep_36_1_70_2 : Sep5 5 (node36.reg 1) (node70.reg 2) :=
  hSys_sep_cross_NA node4 node35 node35 node0 (node4_frame.trans node35_frame.symm) (node4_frame.trans node35_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4)
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (node35.sep 1 2 rfl)
private lemma nsep_70_2_63_3 : Sep5 5 (node70.reg 2) (node63.reg 3) :=
  hSys_sep_cross_AD node4 node35 node4 node0 (node4_frame.trans node35_frame.symm) (SameFrame.refl node4)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4) (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (nsep_35_2_4_3)
private lemma nsep_29_1_71_2 : Sep5 6 (node29.reg 1) (node71.reg 2) :=
  hSys_sep_cross_NA node17 node28 node70 node0 (node17_frame.trans node28_frame.symm) (node17_frame.trans node70_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub (ownCode node17) (ownSep node17)
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) (nsep_28_1_70_2)
private lemma nsep_37_1_71_2 : Sep5 6 (node37.reg 1) (node71.reg 2) :=
  hSys_sep_cross_NA node17 node36 node70 node0 (node17_frame.trans node36_frame.symm) (node17_frame.trans node70_frame.symm)
    sideCode5.code sideCode5.safeSub sideCode5.code sideCode5.safeSub (ownCode node17) (ownSep node17)
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) (nsep_36_1_70_2)
private lemma nsep_71_2_64_3 : Sep5 6 (node71.reg 2) (node64.reg 3) :=
  hSys_sep_cross_AD node17 node70 node63 node0 (node17_frame.trans node70_frame.symm) (node17_frame.trans node63_frame.symm)
    sideCode5.code sideCode5.safeSub (ownCode node17) (ownSep node17) (ownCode node17) (ownSep node17) sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (nsep_70_2_63_3)
private lemma nsep_30_1_72_2 : Sep5 7 (node30.reg 1) (node72.reg 2) :=
  hSys_sep_cross_NA node18 node29 node71 node0 (node18_frame.trans node29_frame.symm) (node18_frame.trans node71_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub (ownCode node18) (ownSep node18)
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) (nsep_29_1_71_2)
private lemma nsep_38_1_72_2 : Sep5 7 (node38.reg 1) (node72.reg 2) :=
  hSys_sep_cross_NA node18 node37 node71 node0 (node18_frame.trans node37_frame.symm) (node18_frame.trans node71_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub (ownCode node18) (ownSep node18)
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) (nsep_37_1_71_2)
private lemma nsep_72_2_65_3 : Sep5 7 (node72.reg 2) (node65.reg 3) :=
  hSys_sep_cross_AD node18 node71 node64 node0 (node18_frame.trans node71_frame.symm) (node18_frame.trans node64_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node18) (ownSep node18) (ownCode node18) (ownSep node18) sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (nsep_71_2_64_3)
private lemma nsep_31_1_73_2 : Sep5 8 (node31.reg 1) (node73.reg 2) :=
  hSys_sep_cross_NA node25 node30 node72 node0 (node25_frame.trans node30_frame.symm) (node25_frame.trans node72_frame.symm)
    sideCode7.code sideCode7.safeSub sideCode7.code sideCode7.safeSub (ownCode node25) (ownSep node25)
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) (nsep_30_1_72_2)
private lemma nsep_39_1_73_2 : Sep5 8 (node39.reg 1) (node73.reg 2) :=
  hSys_sep_cross_NA node25 node38 node72 node0 (node25_frame.trans node38_frame.symm) (node25_frame.trans node72_frame.symm)
    sideCode7.code sideCode7.safeSub sideCode7.code sideCode7.safeSub (ownCode node25) (ownSep node25)
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) (nsep_38_1_72_2)
private lemma nsep_73_2_66_3 : Sep5 8 (node73.reg 2) (node66.reg 3) :=
  hSys_sep_cross_AD node25 node72 node65 node0 (node25_frame.trans node72_frame.symm) (node25_frame.trans node65_frame.symm)
    sideCode7.code sideCode7.safeSub (ownCode node25) (ownSep node25) (ownCode node25) (ownSep node25) sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (nsep_72_2_65_3)
private lemma nsep_32_1_74_2 : Sep5 9 (node32.reg 1) (node74.reg 2) :=
  hSys_sep_cross_NA node26 node31 node73 node0 (node26_frame.trans node31_frame.symm) (node26_frame.trans node73_frame.symm)
    sideCode8.code sideCode8.safeSub sideCode8.code sideCode8.safeSub (ownCode node26) (ownSep node26)
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) (nsep_31_1_73_2)
private lemma nsep_40_1_74_2 : Sep5 9 (node40.reg 1) (node74.reg 2) :=
  hSys_sep_cross_NA node26 node39 node73 node0 (node26_frame.trans node39_frame.symm) (node26_frame.trans node73_frame.symm)
    sideCode8.code sideCode8.safeSub sideCode8.code sideCode8.safeSub (ownCode node26) (ownSep node26)
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) (nsep_39_1_73_2)
private lemma nsep_74_2_67_3 : Sep5 9 (node74.reg 2) (node67.reg 3) :=
  hSys_sep_cross_AD node26 node73 node66 node0 (node26_frame.trans node73_frame.symm) (node26_frame.trans node66_frame.symm)
    sideCode8.code sideCode8.safeSub (ownCode node26) (ownSep node26) (ownCode node26) (ownSep node26) sideCode8.code sideCode8.safeSub
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (nsep_73_2_66_3)
private lemma nsep_33_1_75_2 : Sep5 11 (node33.reg 1) (node75.reg 2) :=
  hSys_sep_cross_NA node27 node32 node74 node15 (node27_frame.trans node32_frame.symm) (node27_frame.trans node74_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub (ownCode node27) (ownSep node27)
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) (nsep_32_1_74_2)
private lemma nsep_41_1_75_2 : Sep5 11 (node41.reg 1) (node75.reg 2) :=
  hSys_sep_cross_NA node27 node40 node74 node15 (node27_frame.trans node40_frame.symm) (node27_frame.trans node74_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub (ownCode node27) (ownSep node27)
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) (nsep_40_1_74_2)
private lemma nsep_75_2_68_3 : Sep5 11 (node75.reg 2) (node68.reg 3) :=
  hSys_sep_cross_AD node27 node74 node67 node15 (node27_frame.trans node74_frame.symm) (node27_frame.trans node67_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node27) (ownSep node27) (ownCode node27) (ownSep node27) sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (nsep_74_2_67_3)
private lemma nsep_34_1_76_3 : Sep5 11 (node34.reg 1) (node76.reg 3) :=
  flipSys_sep_cross (nsep_33_1_75_2)
private lemma nsep_42_1_76_3 : Sep5 11 (node42.reg 1) (node76.reg 3) :=
  flipSys_sep_cross (nsep_41_1_75_2)
private lemma nsep_69_2_76_3 : Sep5 11 (node69.reg 2) (node76.reg 3) :=
  flipSys_sep_cross ((nsep_75_2_68_3).symm)
private lemma nsep_8_1_77_3 : Sep5 3 (node8.reg 1) (node77.reg 3) :=
  hSys_sep_cross_ND node2 node2 node2 node0 (SameFrame.refl node2) (SameFrame.refl node2)
    sideCode2.code sideCode2.safeSub (ownCode node2) (ownSep node2) sideCode2.code sideCode2.safeSub
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) (node2.sep 1 3 rfl)
private lemma nsep_19_2_77_3 : Sep5 3 (node19.reg 2) (node77.reg 3) :=
  hSys_sep_cross_AD node2 node2 node2 node0 (SameFrame.refl node2) (SameFrame.refl node2)
    sideCode2.code sideCode2.safeSub (ownCode node2) (ownSep node2) (ownCode node2) (ownSep node2) sideCode2.code sideCode2.safeSub
    sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) (ownCode_indep node2) (ownSep_subset node2) (ownSep_sep_N node2) sideCode2.indep sideCode2.sub (sideCode2.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node2_flat) (node2.sep 2 3 rfl)
private lemma nsep_9_1_78_3 : Sep5 4 (node9.reg 1) (node78.reg 3) :=
  hSys_sep_cross_ND node3 node8 node77 node0 (node3_frame.trans node8_frame.symm) (node3_frame.trans node77_frame.symm)
    sideCode3.code sideCode3.safeSub (ownCode node3) (ownSep node3) sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) (nsep_8_1_77_3)
private lemma nsep_35_2_78_3 : Sep5 4 (node35.reg 2) (node78.reg 3) :=
  hSys_sep_cross_AD node3 node19 node77 node0 (node3_frame.trans node19_frame.symm) (node3_frame.trans node77_frame.symm)
    sideCode3.code sideCode3.safeSub (ownCode node3) (ownSep node3) (ownCode node3) (ownSep node3) sideCode3.code sideCode3.safeSub
    sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) (ownCode_indep node3) (ownSep_subset node3) (ownSep_sep_N node3) sideCode3.indep sideCode3.sub (sideCode3.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node3_flat) (nsep_19_2_77_3)
private lemma nsep_28_1_79_3 : Sep5 5 (node28.reg 1) (node79.reg 3) :=
  hSys_sep_cross_ND node4 node9 node78 node0 (node4_frame.trans node9_frame.symm) (node4_frame.trans node78_frame.symm)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (nsep_9_1_78_3)
private lemma nsep_70_2_79_3 : Sep5 5 (node70.reg 2) (node79.reg 3) :=
  hSys_sep_cross_AD node4 node35 node78 node0 (node4_frame.trans node35_frame.symm) (node4_frame.trans node78_frame.symm)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4) (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (nsep_35_2_78_3)
private lemma nsep_29_1_80_3 : Sep5 6 (node29.reg 1) (node80.reg 3) :=
  hSys_sep_cross_ND node17 node28 node79 node0 (node17_frame.trans node28_frame.symm) (node17_frame.trans node79_frame.symm)
    sideCode5.code sideCode5.safeSub (ownCode node17) (ownSep node17) sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (nsep_28_1_79_3)
private lemma nsep_71_2_80_3 : Sep5 6 (node71.reg 2) (node80.reg 3) :=
  hSys_sep_cross_AD node17 node70 node79 node0 (node17_frame.trans node70_frame.symm) (node17_frame.trans node79_frame.symm)
    sideCode5.code sideCode5.safeSub (ownCode node17) (ownSep node17) (ownCode node17) (ownSep node17) sideCode5.code sideCode5.safeSub
    sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) (ownCode_indep node17) (ownSep_subset node17) (ownSep_sep_N node17) sideCode5.indep sideCode5.sub (sideCode5.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node17_flat) (nsep_70_2_79_3)
private lemma nsep_30_1_81_3 : Sep5 7 (node30.reg 1) (node81.reg 3) :=
  hSys_sep_cross_ND node18 node29 node80 node0 (node18_frame.trans node29_frame.symm) (node18_frame.trans node80_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node18) (ownSep node18) sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (nsep_29_1_80_3)
private lemma nsep_72_2_81_3 : Sep5 7 (node72.reg 2) (node81.reg 3) :=
  hSys_sep_cross_AD node18 node71 node80 node0 (node18_frame.trans node71_frame.symm) (node18_frame.trans node80_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node18) (ownSep node18) (ownCode node18) (ownSep node18) sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) (ownCode_indep node18) (ownSep_subset node18) (ownSep_sep_N node18) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node18_flat) (nsep_71_2_80_3)
private lemma nsep_31_1_82_3 : Sep5 8 (node31.reg 1) (node82.reg 3) :=
  hSys_sep_cross_ND node25 node30 node81 node0 (node25_frame.trans node30_frame.symm) (node25_frame.trans node81_frame.symm)
    sideCode7.code sideCode7.safeSub (ownCode node25) (ownSep node25) sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (nsep_30_1_81_3)
private lemma nsep_73_2_82_3 : Sep5 8 (node73.reg 2) (node82.reg 3) :=
  hSys_sep_cross_AD node25 node72 node81 node0 (node25_frame.trans node72_frame.symm) (node25_frame.trans node81_frame.symm)
    sideCode7.code sideCode7.safeSub (ownCode node25) (ownSep node25) (ownCode node25) (ownSep node25) sideCode7.code sideCode7.safeSub
    sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) (ownCode_indep node25) (ownSep_subset node25) (ownSep_sep_N node25) sideCode7.indep sideCode7.sub (sideCode7.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node25_flat) (nsep_72_2_81_3)
private lemma nsep_32_1_83_3 : Sep5 9 (node32.reg 1) (node83.reg 3) :=
  hSys_sep_cross_ND node26 node31 node82 node0 (node26_frame.trans node31_frame.symm) (node26_frame.trans node82_frame.symm)
    sideCode8.code sideCode8.safeSub (ownCode node26) (ownSep node26) sideCode8.code sideCode8.safeSub
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (nsep_31_1_82_3)
private lemma nsep_74_2_83_3 : Sep5 9 (node74.reg 2) (node83.reg 3) :=
  hSys_sep_cross_AD node26 node73 node82 node0 (node26_frame.trans node73_frame.symm) (node26_frame.trans node82_frame.symm)
    sideCode8.code sideCode8.safeSub (ownCode node26) (ownSep node26) (ownCode node26) (ownSep node26) sideCode8.code sideCode8.safeSub
    sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) (ownCode_indep node26) (ownSep_subset node26) (ownSep_sep_N node26) sideCode8.indep sideCode8.sub (sideCode8.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node26_flat) (nsep_73_2_82_3)
private lemma nsep_33_1_84_3 : Sep5 11 (node33.reg 1) (node84.reg 3) :=
  hSys_sep_cross_ND node27 node32 node83 node15 (node27_frame.trans node32_frame.symm) (node27_frame.trans node83_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node27) (ownSep node27) sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (nsep_32_1_83_3)
private lemma nsep_75_2_84_3 : Sep5 11 (node75.reg 2) (node84.reg 3) :=
  hSys_sep_cross_AD node27 node74 node83 node15 (node27_frame.trans node74_frame.symm) (node27_frame.trans node83_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node27) (ownSep node27) (ownCode node27) (ownSep node27) sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) (ownCode_indep node27) (ownSep_subset node27) (ownSep_sep_N node27) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node27_flat) (nsep_74_2_83_3)
private lemma nsep_34_1_85_2 : Sep5 11 (node34.reg 1) (node85.reg 2) :=
  flipSys_sep_cross (nsep_33_1_84_3)
private lemma nsep_85_2_76_3 : Sep5 11 (node85.reg 2) (node76.reg 3) :=
  flipSys_sep_cross ((nsep_75_2_84_3).symm)
private lemma nsep_96_1_86_3 : Sep5 6 (node96.reg 1) (node86.reg 3) :=
  hSys_sep_cross_ND node4 node35 node4 node15 (node4_frame.trans node35_frame.symm) (SameFrame.refl node4)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4) (ownCode node4) (ownSep node4)
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (nsep_35_1_4_3)
private lemma nsep_96_2_86_3 : Sep5 6 (node96.reg 2) (node86.reg 3) :=
  hSys_sep_cross_AD node4 node35 node4 node15 (node4_frame.trans node35_frame.symm) (SameFrame.refl node4)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4) (ownCode node4) (ownSep node4) (ownCode node4) (ownSep node4)
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (nsep_35_2_4_3)
private lemma nsep_96_2_92_3 : Sep5 6 (node96.reg 2) (node92.reg 3) :=
  hSys_sep_cross_AD node4 node35 node78 node15 (node4_frame.trans node35_frame.symm) (node4_frame.trans node78_frame.symm)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4) (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (nsep_35_2_78_3)
private lemma nsep_97_1_87_3 : Sep5 9 (node97.reg 1) (node87.reg 3) :=
  hSys_sep_cross_ND node86 node96 node86 node16 (node86_frame.trans node96_frame.symm) (SameFrame.refl node86)
    sideCode6.code sideCode6.safeSub (ownCode node86) (ownSep node86) (ownCode node86) (ownSep node86)
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) (nsep_96_1_86_3)
private lemma nsep_97_2_87_3 : Sep5 9 (node97.reg 2) (node87.reg 3) :=
  hSys_sep_cross_AD node86 node96 node86 node16 (node86_frame.trans node96_frame.symm) (SameFrame.refl node86)
    sideCode6.code sideCode6.safeSub (ownCode node86) (ownSep node86) (ownCode node86) (ownSep node86) (ownCode node86) (ownSep node86)
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) (nsep_96_2_86_3)
private lemma nsep_97_2_93_3 : Sep5 9 (node97.reg 2) (node93.reg 3) :=
  hSys_sep_cross_AD node86 node96 node92 node16 (node86_frame.trans node96_frame.symm) (node86_frame.trans node92_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node86) (ownSep node86) (ownCode node86) (ownSep node86) sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) (nsep_96_2_92_3)
private lemma nsep_98_2_90_3 : Sep5 16 (node98.reg 2) (node90.reg 3) :=
  hSys_sep_cross_AD node87 node97 node87 node24 (node87_frame.trans node97_frame.symm) (SameFrame.refl node87)
    sideCode9.code sideCode9.safeSub (ownCode node87) (ownSep node87) (ownCode node87) (ownSep node87) sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (nsep_97_2_87_3)
private lemma nsep_98_2_94_3 : Sep5 16 (node98.reg 2) (node94.reg 3) :=
  hSys_sep_cross_AD node87 node97 node93 node24 (node87_frame.trans node97_frame.symm) (node87_frame.trans node93_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node87) (ownSep node87) (ownCode node87) (ownSep node87) sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (nsep_97_2_93_3)
private lemma nsep_91_2_99_3 : Sep5 16 (node91.reg 2) (node99.reg 3) :=
  flipSys_sep_cross ((nsep_98_2_90_3).symm)
private lemma nsep_95_2_99_3 : Sep5 16 (node95.reg 2) (node99.reg 3) :=
  flipSys_sep_cross ((nsep_98_2_94_3).symm)
private lemma nsep_100_1_90_3 : Sep5 16 (node100.reg 1) (node90.reg 3) :=
  hSys_sep_cross_ND node87 node97 node87 node24 (node87_frame.trans node97_frame.symm) (SameFrame.refl node87)
    sideCode9.code sideCode9.safeSub (ownCode node87) (ownSep node87) sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (nsep_97_1_87_3)
private lemma nsep_100_1_98_2 : Sep5 16 (node100.reg 1) (node98.reg 2) :=
  hSys_sep_cross_NA node87 node97 node97 node24 (node87_frame.trans node97_frame.symm) (node87_frame.trans node97_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub (ownCode node87) (ownSep node87)
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) (node97.sep 1 2 rfl)
private lemma nsep_101_1_91_2 : Sep5 16 (node101.reg 1) (node91.reg 2) :=
  flipSys_sep_cross (nsep_100_1_90_3)
private lemma nsep_101_1_99_3 : Sep5 16 (node101.reg 1) (node99.reg 3) :=
  flipSys_sep_cross (nsep_100_1_98_2)
private lemma nsep_102_1_92_3 : Sep5 6 (node102.reg 1) (node92.reg 3) :=
  hSys_sep_cross_ND node4 node9 node78 node15 (node4_frame.trans node9_frame.symm) (node4_frame.trans node78_frame.symm)
    sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4) sideCode4.code sideCode4.safeSub
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (nsep_9_1_78_3)
private lemma nsep_102_1_96_2 : Sep5 6 (node102.reg 1) (node96.reg 2) :=
  hSys_sep_cross_NA node4 node9 node35 node15 (node4_frame.trans node9_frame.symm) (node4_frame.trans node35_frame.symm)
    sideCode4.code sideCode4.safeSub sideCode4.code sideCode4.safeSub (ownCode node4) (ownSep node4)
    sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) sideCode4.indep sideCode4.sub (sideCode4.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node4_flat) (ownCode_indep node4) (ownSep_subset node4) (ownSep_sep_N node4) (nsep_9_1_35_2)
private lemma nsep_103_1_93_3 : Sep5 9 (node103.reg 1) (node93.reg 3) :=
  hSys_sep_cross_ND node86 node102 node92 node16 (node86_frame.trans node102_frame.symm) (node86_frame.trans node92_frame.symm)
    sideCode6.code sideCode6.safeSub (ownCode node86) (ownSep node86) sideCode6.code sideCode6.safeSub
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) (nsep_102_1_92_3)
private lemma nsep_103_1_97_2 : Sep5 9 (node103.reg 1) (node97.reg 2) :=
  hSys_sep_cross_NA node86 node102 node96 node16 (node86_frame.trans node102_frame.symm) (node86_frame.trans node96_frame.symm)
    sideCode6.code sideCode6.safeSub sideCode6.code sideCode6.safeSub (ownCode node86) (ownSep node86)
    sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) sideCode6.indep sideCode6.sub (sideCode6.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node86_flat) (ownCode_indep node86) (ownSep_subset node86) (ownSep_sep_N node86) (nsep_102_1_96_2)
private lemma nsep_104_1_94_3 : Sep5 16 (node104.reg 1) (node94.reg 3) :=
  hSys_sep_cross_ND node87 node103 node93 node24 (node87_frame.trans node103_frame.symm) (node87_frame.trans node93_frame.symm)
    sideCode9.code sideCode9.safeSub (ownCode node87) (ownSep node87) sideCode9.code sideCode9.safeSub
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (nsep_103_1_93_3)
private lemma nsep_104_1_98_2 : Sep5 16 (node104.reg 1) (node98.reg 2) :=
  hSys_sep_cross_NA node87 node103 node97 node24 (node87_frame.trans node103_frame.symm) (node87_frame.trans node97_frame.symm)
    sideCode9.code sideCode9.safeSub sideCode9.code sideCode9.safeSub (ownCode node87) (ownSep node87)
    sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) sideCode9.indep sideCode9.sub (sideCode9.sep_of_isFlat (fun _ hx _ h => mem_evenSet5_of_adj hx h) (fun _ hx _ h => mem_oddSet5_of_adj hx h) node87_flat) (ownCode_indep node87) (ownSep_subset node87) (ownSep_sep_N node87) (nsep_103_1_97_2)
private lemma nsep_105_1_95_2 : Sep5 16 (node105.reg 1) (node95.reg 2) :=
  flipSys_sep_cross (nsep_104_1_94_3)
private lemma nsep_105_1_99_3 : Sep5 16 (node105.reg 1) (node99.reg 3) :=
  flipSys_sep_cross (nsep_104_1_98_2)

private lemma prodSet5_3_card {a b c : ℕ}
    (A : Finset (Fin a → V5)) (B : Finset (Fin b → V5)) (C : Finset (Fin c → V5)) :
    (prodSet5 (prodSet5 A B) C).card = A.card * B.card * C.card := by
  rw [prodSet5_card, prodSet5_card]

private lemma prodSet5_4_card {a b c d : ℕ}
    (A : Finset (Fin a → V5)) (B : Finset (Fin b → V5))
    (C : Finset (Fin c → V5)) (D : Finset (Fin d → V5)) :
    (prodSet5 (prodSet5 (prodSet5 A B) C) D).card = A.card * B.card * C.card * D.card := by
  rw [prodSet5_card, prodSet5_card, prodSet5_card]

private lemma triple_sep_0 {A1 A2 : Finset (Fin 8 → V5)} {B1 B2 : Finset (Fin 16 → V5)}
    {C1 C2 : Finset (Fin 11 → V5)} (h : Sep5 8 A1 A2) :
    Sep5 35 (prodSet5 (prodSet5 A1 B1) C1) (prodSet5 (prodSet5 A2 B2) C2) :=
  @prodSet5_sep_left 24 11 _ _ C1 C2 (@prodSet5_sep_left 8 16 A1 A2 B1 B2 h)
private lemma triple_sep_1 {A1 A2 : Finset (Fin 8 → V5)} {B1 B2 : Finset (Fin 16 → V5)}
    {C1 C2 : Finset (Fin 11 → V5)} (h : Sep5 16 B1 B2) :
    Sep5 35 (prodSet5 (prodSet5 A1 B1) C1) (prodSet5 (prodSet5 A2 B2) C2) :=
  @prodSet5_sep_left 24 11 _ _ C1 C2 (@prodSet5_sep_right 8 16 A1 A2 B1 B2 h)
private lemma triple_sep_2 {A1 A2 : Finset (Fin 8 → V5)} {B1 B2 : Finset (Fin 16 → V5)}
    {C1 C2 : Finset (Fin 11 → V5)} (h : Sep5 11 C1 C2) :
    Sep5 35 (prodSet5 (prodSet5 A1 B1) C1) (prodSet5 (prodSet5 A2 B2) C2) :=
  @prodSet5_sep_right 24 11 _ _ C1 C2 h
private lemma k4_sep_0 {A1 A2 B1 B2 C1 C2 D1 D2 : Finset (Fin 35 → V5)} (h : Sep5 35 A1 A2) :
    Sep5 140 (prodSet5 (prodSet5 (prodSet5 A1 B1) C1) D1) (prodSet5 (prodSet5 (prodSet5 A2 B2) C2) D2) :=
  @prodSet5_sep_left 105 35 _ _ D1 D2 (@prodSet5_sep_left 70 35 _ _ C1 C2 (@prodSet5_sep_left 35 35 A1 A2 B1 B2 h))
private lemma k4_sep_1 {A1 A2 B1 B2 C1 C2 D1 D2 : Finset (Fin 35 → V5)} (h : Sep5 35 B1 B2) :
    Sep5 140 (prodSet5 (prodSet5 (prodSet5 A1 B1) C1) D1) (prodSet5 (prodSet5 (prodSet5 A2 B2) C2) D2) :=
  @prodSet5_sep_left 105 35 _ _ D1 D2 (@prodSet5_sep_left 70 35 _ _ C1 C2 (@prodSet5_sep_right 35 35 A1 A2 B1 B2 h))
private lemma k4_sep_2 {A1 A2 B1 B2 C1 C2 D1 D2 : Finset (Fin 35 → V5)} (h : Sep5 35 C1 C2) :
    Sep5 140 (prodSet5 (prodSet5 (prodSet5 A1 B1) C1) D1) (prodSet5 (prodSet5 (prodSet5 A2 B2) C2) D2) :=
  @prodSet5_sep_left 105 35 _ _ D1 D2 (@prodSet5_sep_right 70 35 _ _ C1 C2 h)
private lemma k4_sep_3 {A1 A2 B1 B2 C1 C2 D1 D2 : Finset (Fin 35 → V5)} (h : Sep5 35 D1 D2) :
    Sep5 140 (prodSet5 (prodSet5 (prodSet5 A1 B1) C1) D1) (prodSet5 (prodSet5 (prodSet5 A2 B2) C2) D2) :=
  @prodSet5_sep_right 105 35 _ _ D1 D2 h

noncomputable def triple0 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 0) (node89.reg 0)) (node62.reg 0)
private lemma triple0_indep : IsIndep5 35 triple0 :=
  prodSet5_indep (prodSet5_indep (node14.indep 0) (node89.indep 0)) (node62.indep 0)
private lemma triple0_card : triple0.card = 467094315620023550777647539107826248256236336238066197080892835004513794602141375210767655 := by
  have hc := prodSet5_3_card (node14.reg 0) (node89.reg 0) (node62.reg 0)
  rw [node14_cards.1, node89_cards.1, node62_cards.1] at hc
  exact hc
noncomputable def triple1 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 0) (node89.reg 5)) (node69.reg 2)
private lemma triple1_indep : IsIndep5 35 triple1 :=
  prodSet5_indep (prodSet5_indep (node14.indep 0) (node89.indep 5)) (node69.indep 2)
private lemma triple1_card : triple1.card = 10316616545777016527565279614583760078262628255940633329094422489694898691083246375567936 := by
  have hc := prodSet5_3_card (node14.reg 0) (node89.reg 5) (node69.reg 2)
  rw [node14_cards.1, node89_cards.2.2.2.2.2.1, node69_cards.2.2.1] at hc
  exact hc
noncomputable def triple2 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node95.reg 2)) (node62.reg 6)
private lemma triple2_indep : IsIndep5 35 triple2 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node95.indep 2)) (node62.indep 6)
private lemma triple2_card : triple2.card = 6101716211325353906650686584888939003442472702703966191884263138783214299676329042517680 := by
  have hc := prodSet5_3_card (node14.reg 1) (node95.reg 2) (node62.reg 6)
  rw [node14_cards.2.1, node95_cards.2.2.1, node62_cards.2.2.2.2.2.2] at hc
  exact hc
noncomputable def triple3 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node99.reg 3)) (node62.reg 5)
private lemma triple3_indep : IsIndep5 35 triple3 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node99.indep 3)) (node62.indep 5)
private lemma triple3_card : triple3.card = 8357652782281196112060698170218521988075614927190569551268928276166572854711455559124640 := by
  have hc := prodSet5_3_card (node14.reg 1) (node99.reg 3) (node62.reg 5)
  rw [node14_cards.2.1, node99_cards.2.2.2.1, node62_cards.2.2.2.2.2.1] at hc
  exact hc
noncomputable def triple4 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node89.reg 6)) (node76.reg 3)
private lemma triple4_indep : IsIndep5 35 triple4 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node89.indep 6)) (node76.indep 3)
private lemma triple4_card : triple4.card = 8029975894626489426931212760685237456802743957206071456017208968187351335387682210887808 := by
  have hc := prodSet5_3_card (node14.reg 1) (node89.reg 6) (node76.reg 3)
  rw [node14_cards.2.1, node89_cards.2.2.2.2.2.2, node76_cards.2.2.2.1] at hc
  exact hc
noncomputable def triple5 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 2) (node89.reg 0)) (node62.reg 5)
private lemma triple5_indep : IsIndep5 35 triple5 :=
  prodSet5_indep (prodSet5_indep (node14.indep 2) (node89.indep 0)) (node62.indep 5)
private lemma triple5_card : triple5.card = 10738538077654736730152825899266138317195271302626227244146505343363306666752672050124320 := by
  have hc := prodSet5_3_card (node14.reg 2) (node89.reg 0) (node62.reg 5)
  rw [node14_cards.2.2.1, node89_cards.1, node62_cards.2.2.2.2.2.1] at hc
  exact hc
noncomputable def triple6 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 2) (node89.reg 5)) (node42.reg 1)
private lemma triple6_indep : IsIndep5 35 triple6 :=
  prodSet5_indep (prodSet5_indep (node14.indep 2) (node89.indep 5)) (node42.indep 1)
private lemma triple6_card : triple6.card = 5577190239046283176041951454875822963453398415747770135829289209053633993944260761187840 := by
  have hc := prodSet5_3_card (node14.reg 2) (node89.reg 5) (node42.reg 1)
  rw [node14_cards.2.2.1, node89_cards.2.2.2.2.2.1, node42_cards.2.1] at hc
  exact hc
noncomputable def triple7 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 2) (node89.reg 5)) (node76.reg 3)
private lemma triple7_indep : IsIndep5 35 triple7 :=
  prodSet5_indep (prodSet5_indep (node14.indep 2) (node89.indep 5)) (node76.indep 3)
private lemma triple7_card : triple7.card = 3561110449877423885792002159292644878355575343387350464463676042719633385971039539787264 := by
  have hc := prodSet5_3_card (node14.reg 2) (node89.reg 5) (node76.reg 3)
  rw [node14_cards.2.2.1, node89_cards.2.2.2.2.2.1, node76_cards.2.2.2.1] at hc
  exact hc
noncomputable def triple8 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 3) (node89.reg 0)) (node62.reg 6)
private lemma triple8_indep : IsIndep5 35 triple8 :=
  prodSet5_indep (prodSet5_indep (node14.indep 3) (node89.indep 0)) (node62.indep 6)
private lemma triple8_card : triple8.card = 11151837356329967397487764658630933973806009540424231267642261380104190285003326955789680 := by
  have hc := prodSet5_3_card (node14.reg 3) (node89.reg 0) (node62.reg 6)
  rw [node14_cards.2.2.2.1, node89_cards.1, node62_cards.2.2.2.2.2.2] at hc
  exact hc
noncomputable def triple9 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 3) (node89.reg 6)) (node42.reg 1)
private lemma triple9_indep : IsIndep5 35 triple9 :=
  prodSet5_indep (prodSet5_indep (node14.indep 3) (node89.indep 6)) (node42.indep 1)
private lemma triple9_card : triple9.card = 5791842241596688211211079496328435094586347869959231050492384316456680000731908313980160 := by
  have hc := prodSet5_3_card (node14.reg 3) (node89.reg 6) (node42.reg 1)
  rw [node14_cards.2.2.2.1, node89_cards.2.2.2.2.2.2, node42_cards.2.1] at hc
  exact hc
noncomputable def triple10 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 3) (node89.reg 6)) (node76.reg 3)
private lemma triple10_indep : IsIndep5 35 triple10 :=
  prodSet5_indep (prodSet5_indep (node14.indep 3) (node89.indep 6)) (node76.indep 3)
private lemma triple10_card : triple10.card = 3698168620139888789075277104340876684021533710998801036748735079185489050110055318625536 := by
  have hc := prodSet5_3_card (node14.reg 3) (node89.reg 6) (node76.reg 3)
  rw [node14_cards.2.2.2.1, node89_cards.2.2.2.2.2.2, node76_cards.2.2.2.1] at hc
  exact hc
noncomputable def triple11 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 5) (node101.reg 1)) (node76.reg 3)
private lemma triple11_indep : IsIndep5 35 triple11 :=
  prodSet5_indep (prodSet5_indep (node14.indep 5) (node101.indep 1)) (node76.indep 3)
private lemma triple11_card : triple11.card = 6393952157100213497279035929618042038421224830629509619836861138803228438925703008865024 := by
  have hc := prodSet5_3_card (node14.reg 5) (node101.reg 1) (node76.reg 3)
  rw [node14_cards.2.2.2.2.2.1, node101_cards.2.1, node76_cards.2.2.2.1] at hc
  exact hc
noncomputable def triple12 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 5) (node99.reg 3)) (node42.reg 1)
private lemma triple12_indep : IsIndep5 35 triple12 :=
  prodSet5_indep (prodSet5_indep (node14.indep 5) (node99.indep 3)) (node42.indep 1)
private lemma triple12_card : triple12.card = 7105472153743778418424230262602123517787378746239307170677342002124076263815815191526400 := by
  have hc := prodSet5_3_card (node14.reg 5) (node99.reg 3) (node42.reg 1)
  rw [node14_cards.2.2.2.2.2.1, node99_cards.2.2.2.1, node42_cards.2.1] at hc
  exact hc
noncomputable def triple13 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 5) (node99.reg 3)) (node76.reg 3)
private lemma triple13_indep : IsIndep5 35 triple13 :=
  prodSet5_indep (prodSet5_indep (node14.indep 5) (node99.indep 3)) (node76.indep 3)
private lemma triple13_card : triple13.card = 4536938862307298612852681192578294520232315249548687620053038220407094766785852047293440 := by
  have hc := prodSet5_3_card (node14.reg 5) (node99.reg 3) (node76.reg 3)
  rw [node14_cards.2.2.2.2.2.1, node99_cards.2.2.2.1, node76_cards.2.2.2.1] at hc
  exact hc
noncomputable def triple14 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 6) (node101.reg 1)) (node85.reg 2)
private lemma triple14_indep : IsIndep5 35 triple14 :=
  prodSet5_indep (prodSet5_indep (node14.indep 6) (node101.indep 1)) (node85.indep 2)
private lemma triple14_card : triple14.card = 4672503499419386786473141640874723028077048914690795491419244678356205397676475275709056 := by
  have hc := prodSet5_3_card (node14.reg 6) (node101.reg 1) (node85.reg 2)
  rw [node14_cards.2.2.2.2.2.2, node101_cards.2.1, node85_cards.2.2.1] at hc
  exact hc
noncomputable def triple15 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 6) (node91.reg 2)) (node62.reg 0)
private lemma triple15_indep : IsIndep5 35 triple15 :=
  prodSet5_indep (prodSet5_indep (node14.indep 6) (node91.indep 2)) (node62.indep 0)
private lemma triple15_card : triple15.card = 9800210841038008076149010773520107037046770064455321462762340339183446761216819444765440 := by
  have hc := prodSet5_3_card (node14.reg 6) (node91.reg 2) (node62.reg 0)
  rw [node14_cards.2.2.2.2.2.2, node91_cards.2.2.1, node62_cards.1] at hc
  exact hc
noncomputable def triple16 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 6) (node99.reg 3)) (node69.reg 2)
private lemma triple16_indep : IsIndep5 35 triple16 :=
  prodSet5_indep (prodSet5_indep (node14.indep 6) (node99.indep 3)) (node69.indep 2)
private lemma triple16_card : triple16.card = 3304003836930187509668823280267642106132734540958335428203442154474770575276745900474880 := by
  have hc := prodSet5_3_card (node14.reg 6) (node99.reg 3) (node69.reg 2)
  rw [node14_cards.2.2.2.2.2.2, node99_cards.2.2.2.1, node69_cards.2.2.1] at hc
  exact hc
noncomputable def triple17 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node105.reg 1)) (node62.reg 6)
private lemma triple17_indep : IsIndep5 35 triple17 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node105.indep 1)) (node62.indep 6)
private lemma triple17_card : triple17.card = 11620245680092559346694570689678521210979958761446500008547349480199179653868033246998344 := by
  have hc := prodSet5_3_card (node14.reg 1) (node105.reg 1) (node62.reg 6)
  rw [node14_cards.2.1, node105_cards.2.1, node62_cards.2.2.2.2.2.2] at hc
  exact hc
noncomputable def triple18 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node89.reg 6)) (node42.reg 1)
private lemma triple18_indep : IsIndep5 35 triple18 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node89.indep 6)) (node42.indep 1)
private lemma triple18_card : triple18.card = 12576050029795993975811352993637059612047975797215122847737192886013736428578281754212480 := by
  have hc := prodSet5_3_card (node14.reg 1) (node89.reg 6) (node42.reg 1)
  rw [node14_cards.2.1, node89_cards.2.2.2.2.2.2, node42_cards.2.1] at hc
  exact hc
noncomputable def triple19 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 6) (node101.reg 1)) (node34.reg 1)
private lemma triple19_indep : IsIndep5 35 triple19 :=
  prodSet5_indep (prodSet5_indep (node14.indep 6) (node101.indep 1)) (node34.indep 1)
private lemma triple19_card : triple19.card = 9998441171140257818987215590820111768423234121148122901917715596490342307680200960518912 := by
  have hc := prodSet5_3_card (node14.reg 6) (node101.reg 1) (node34.reg 1)
  rw [node14_cards.2.2.2.2.2.2, node101_cards.2.1, node34_cards.2.1] at hc
  exact hc
noncomputable def triple20 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 6) (node89.reg 6)) (node62.reg 6)
private lemma triple20_indep : IsIndep5 35 triple20 :=
  prodSet5_indep (prodSet5_indep (node14.indep 6) (node89.indep 6)) (node62.indep 6)
private lemma triple20_card : triple20.card = 337759721186508724097132324142449844481325289396652359911282508327981833665962080141312 := by
  have hc := prodSet5_3_card (node14.reg 6) (node89.reg 6) (node62.reg 6)
  rw [node14_cards.2.2.2.2.2.2, node89_cards.2.2.2.2.2.2, node62_cards.2.2.2.2.2.2] at hc
  exact hc
noncomputable def triple21 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node105.reg 1)) (node62.reg 5)
private lemma triple21_indep : IsIndep5 35 triple21 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node105.indep 1)) (node62.indep 5)
private lemma triple21_card : triple21.card = 11620245680092559346694570689678521210979958761446500008547349480199179653868033246998344 := by
  have hc := prodSet5_3_card (node14.reg 1) (node105.reg 1) (node62.reg 5)
  rw [node14_cards.2.1, node105_cards.2.1, node62_cards.2.2.2.2.2.1] at hc
  exact hc
noncomputable def triple22 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node89.reg 5)) (node42.reg 1)
private lemma triple22_indep : IsIndep5 35 triple22 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node89.indep 5)) (node42.indep 1)
private lemma triple22_card : triple22.card = 12576050029795993975811352993637059612047975797215122847737192886013736428578281754212480 := by
  have hc := prodSet5_3_card (node14.reg 1) (node89.reg 5) (node42.reg 1)
  rw [node14_cards.2.1, node89_cards.2.2.2.2.2.1, node42_cards.2.1] at hc
  exact hc
noncomputable def triple23 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 5) (node101.reg 1)) (node34.reg 1)
private lemma triple23_indep : IsIndep5 35 triple23 :=
  prodSet5_indep (prodSet5_indep (node14.indep 5) (node101.indep 1)) (node34.indep 1)
private lemma triple23_card : triple23.card = 9998441171140257818987215590820111768423234121148122901917715596490342307680200960518912 := by
  have hc := prodSet5_3_card (node14.reg 5) (node101.reg 1) (node34.reg 1)
  rw [node14_cards.2.2.2.2.2.1, node101_cards.2.1, node34_cards.2.1] at hc
  exact hc
noncomputable def triple24 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 5) (node89.reg 6)) (node62.reg 6)
private lemma triple24_indep : IsIndep5 35 triple24 :=
  prodSet5_indep (prodSet5_indep (node14.indep 5) (node89.indep 6)) (node62.indep 6)
private lemma triple24_card : triple24.card = 337759721186508724097132324142449844481325289396652359911282508327981833665962080141312 := by
  have hc := prodSet5_3_card (node14.reg 5) (node89.reg 6) (node62.reg 6)
  rw [node14_cards.2.2.2.2.2.1, node89_cards.2.2.2.2.2.2, node62_cards.2.2.2.2.2.2] at hc
  exact hc
noncomputable def triple25 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node89.reg 0)) (node76.reg 3)
private lemma triple25_indep : IsIndep5 35 triple25 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node89.indep 0)) (node76.indep 3)
private lemma triple25_card : triple25.card = 86989423467287999122960790093641156291665226738665309702915775912539807131820531219908070 := by
  have hc := prodSet5_3_card (node14.reg 1) (node89.reg 0) (node76.reg 3)
  rw [node14_cards.2.1, node89_cards.1, node76_cards.2.2.2.1] at hc
  exact hc
noncomputable def triple26 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node99.reg 3)) (node42.reg 1)
private lemma triple26_indep : IsIndep5 35 triple26 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node99.indep 3)) (node42.indep 1)
private lemma triple26_card : triple26.card = 47022620993383894174350400703655869943412125914824881284265066323933564701712144251052200 := by
  have hc := prodSet5_3_card (node14.reg 1) (node99.reg 3) (node42.reg 1)
  rw [node14_cards.2.1, node99_cards.2.2.2.1, node42_cards.2.1] at hc
  exact hc
noncomputable def triple27 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 3) (node89.reg 0)) (node62.reg 0)
private lemma triple27_indep : IsIndep5 35 triple27 :=
  prodSet5_indep (prodSet5_indep (node14.indep 3) (node89.indep 0)) (node62.indep 0)
private lemma triple27_card : triple27.card = 121935908559710713779801761645225866314451234748995911522068362414681800685846779055974810 := by
  have hc := prodSet5_3_card (node14.reg 3) (node89.reg 0) (node62.reg 0)
  rw [node14_cards.2.2.2.1, node89_cards.1, node62_cards.1] at hc
  exact hc
noncomputable def triple28 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 3) (node95.reg 2)) (node62.reg 6)
private lemma triple28_indep : IsIndep5 35 triple28 :=
  prodSet5_indep (prodSet5_indep (node14.indep 3) (node95.indep 2)) (node62.indep 6)
private lemma triple28_card : triple28.card = 2810117454626790346164734531346715104936253242306416177656546984755917862338209848238560 := by
  have hc := prodSet5_3_card (node14.reg 3) (node95.reg 2) (node62.reg 6)
  rw [node14_cards.2.2.2.1, node95_cards.2.2.1, node62_cards.2.2.2.2.2.2] at hc
  exact hc
noncomputable def triple29 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 3) (node89.reg 5)) (node85.reg 2)
private lemma triple29_indep : IsIndep5 35 triple29 :=
  prodSet5_indep (prodSet5_indep (node14.indep 3) (node89.indep 5)) (node85.indep 2)
private lemma triple29_card : triple29.card = 2702507837794534115093471730095256038323428481114508449931767942481703536618886578995584 := by
  have hc := prodSet5_3_card (node14.reg 3) (node89.reg 5) (node85.reg 2)
  rw [node14_cards.2.2.2.1, node89_cards.2.2.2.2.2.1, node85_cards.2.2.1] at hc
  exact hc
noncomputable def triple30 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node89.reg 0)) (node69.reg 2)
private lemma triple30_indep : IsIndep5 35 triple30 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node89.indep 0)) (node69.indep 2)
private lemma triple30_card : triple30.card = 63349627938803199153901828410254928086942479872292772493987499348735336489692779814670765 := by
  have hc := prodSet5_3_card (node14.reg 1) (node89.reg 0) (node69.reg 2)
  rw [node14_cards.2.1, node89_cards.1, node69_cards.2.2.1] at hc
  exact hc
noncomputable def triple31 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node95.reg 2)) (node42.reg 1)
private lemma triple31_indep : IsIndep5 35 triple31 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node95.indep 2)) (node42.indep 1)
private lemma triple31_card : triple31.card = 34330056092139404933125283924266971995143960711274510820068405519344321177375756922873900 := by
  have hc := prodSet5_3_card (node14.reg 1) (node95.reg 2) (node42.reg 1)
  rw [node14_cards.2.1, node95_cards.2.2.1, node42_cards.2.1] at hc
  exact hc
noncomputable def triple32 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 2) (node89.reg 0)) (node62.reg 0)
private lemma triple32_indep : IsIndep5 35 triple32 :=
  prodSet5_indep (prodSet5_indep (node14.indep 2) (node89.indep 0)) (node62.indep 0)
private lemma triple32_card : triple32.card = 117416830542155901945579963523229644820334392760244437581788516527882499393079365891856940 := by
  have hc := prodSet5_3_card (node14.reg 2) (node89.reg 0) (node62.reg 0)
  rw [node14_cards.2.2.1, node89_cards.1, node62_cards.1] at hc
  exact hc
noncomputable def triple33 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 2) (node95.reg 2)) (node62.reg 6)
private lemma triple33_indep : IsIndep5 35 triple33 :=
  prodSet5_indep (prodSet5_indep (node14.indep 2) (node95.indep 2)) (node62.indep 6)
private lemma triple33_card : triple33.card = 2705971430982472510103581773406251850669990297178628656448678760222884607527560675749440 := by
  have hc := prodSet5_3_card (node14.reg 2) (node95.reg 2) (node62.reg 6)
  rw [node14_cards.2.2.1, node95_cards.2.2.1, node62_cards.2.2.2.2.2.2] at hc
  exact hc
noncomputable def triple34 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 2) (node89.reg 5)) (node85.reg 2)
private lemma triple34_indep : IsIndep5 35 triple34 :=
  prodSet5_indep (prodSet5_indep (node14.indep 2) (node89.indep 5)) (node85.indep 2)
private lemma triple34_card : triple34.card = 2602349944141194378078770808713855872644458904783063800954224800448962858978836586767616 := by
  have hc := prodSet5_3_card (node14.reg 2) (node89.reg 5) (node85.reg 2)
  rw [node14_cards.2.2.1, node89_cards.2.2.2.2.2.1, node85_cards.2.2.1] at hc
  exact hc
noncomputable def triple35 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node52.reg 0) (node89.reg 6)) (node76.reg 3)
private lemma triple35_indep : IsIndep5 35 triple35 :=
  prodSet5_indep (prodSet5_indep (node52.indep 0) (node89.indep 6)) (node76.indep 3)
private lemma triple35_card : triple35.card = 14175556651128333676823984609104365912603710061898777634635592686510828648067200903187328 := by
  have hc := prodSet5_3_card (node52.reg 0) (node89.reg 6) (node76.reg 3)
  rw [node52_cards.1, node89_cards.2.2.2.2.2.2, node76_cards.2.2.2.1] at hc
  exact hc
noncomputable def triple36 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node105.reg 1)) (node42.reg 1)
private lemma triple36_indep : IsIndep5 35 triple36 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node105.indep 1)) (node42.indep 1)
private lemma triple36_card : triple36.card = 65378931465475013867513407642425338147663465450950956616220522616072496109926225226996370 := by
  have hc := prodSet5_3_card (node14.reg 1) (node105.reg 1) (node42.reg 1)
  rw [node14_cards.2.1, node105_cards.2.1, node42_cards.2.1] at hc
  exact hc
noncomputable def triple37 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node89.reg 6)) (node69.reg 2)
private lemma triple37_indep : IsIndep5 35 triple37 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node89.indep 6)) (node69.indep 2)
private lemma triple37_card : triple37.card = 5847791202725230377827359112433009423740597428600869387390394366301694157284127329377216 := by
  have hc := prodSet5_3_card (node14.reg 1) (node89.reg 6) (node69.reg 2)
  rw [node14_cards.2.1, node89_cards.2.2.2.2.2.2, node69_cards.2.2.1] at hc
  exact hc
noncomputable def triple38 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 2) (node105.reg 1)) (node62.reg 5)
private lemma triple38_indep : IsIndep5 35 triple38 :=
  prodSet5_indep (prodSet5_indep (node14.indep 2) (node105.indep 1)) (node62.indep 5)
private lemma triple38_card : triple38.card = 5153312894651649803941945465492759689428035973893750979040278515479176030000782872493152 := by
  have hc := prodSet5_3_card (node14.reg 2) (node105.reg 1) (node62.reg 5)
  rw [node14_cards.2.2.1, node105_cards.2.1, node62_cards.2.2.2.2.2.1] at hc
  exact hc
noncomputable def triple39 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 2) (node99.reg 3)) (node62.reg 5)
private lemma triple39_indep : IsIndep5 35 triple39 :=
  prodSet5_indep (prodSet5_indep (node14.indep 2) (node99.indep 3)) (node62.indep 5)
private lemma triple39_card : triple39.card = 3706427646855729898255455812878773933285556148935923345002517562391405178927374297781120 := by
  have hc := prodSet5_3_card (node14.reg 2) (node99.reg 3) (node62.reg 5)
  rw [node14_cards.2.2.1, node99_cards.2.2.2.1, node62_cards.2.2.2.2.2.1] at hc
  exact hc
noncomputable def triple40 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 2) (node89.reg 5)) (node34.reg 1)
private lemma triple40_indep : IsIndep5 35 triple40 :=
  prodSet5_indep (prodSet5_indep (node14.indep 2) (node89.indep 5)) (node34.indep 1)
private lemma triple40_card : triple40.card = 5568629927500126677583217008672983362766549379335281319932465916346431775224938216044032 := by
  have hc := prodSet5_3_card (node14.reg 2) (node89.reg 5) (node34.reg 1)
  rw [node14_cards.2.2.1, node89_cards.2.2.2.2.2.1, node34_cards.2.1] at hc
  exact hc
noncomputable def triple41 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 3) (node105.reg 1)) (node62.reg 6)
private lemma triple41_indep : IsIndep5 35 triple41 :=
  prodSet5_indep (prodSet5_indep (node14.indep 3) (node105.indep 1)) (node62.indep 6)
private lemma triple41_card : triple41.card = 5351650926024766351135173166714556211038948093743252633285477947534836174193165848167248 := by
  have hc := prodSet5_3_card (node14.reg 3) (node105.reg 1) (node62.reg 6)
  rw [node14_cards.2.2.2.1, node105_cards.2.1, node62_cards.2.2.2.2.2.2] at hc
  exact hc
noncomputable def triple42 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 3) (node99.reg 3)) (node62.reg 5)
private lemma triple42_indep : IsIndep5 35 triple42 :=
  prodSet5_indep (prodSet5_indep (node14.indep 3) (node99.indep 3)) (node62.indep 5)
private lemma triple42_card : triple42.card = 3849078709954810518102545832063642034721209132293659408576471421976075557776293710242880 := by
  have hc := prodSet5_3_card (node14.reg 3) (node99.reg 3) (node62.reg 5)
  rw [node14_cards.2.2.2.1, node99_cards.2.2.2.1, node62_cards.2.2.2.2.2.1] at hc
  exact hc
noncomputable def triple43 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 3) (node89.reg 5)) (node34.reg 1)
private lemma triple43_indep : IsIndep5 35 triple43 :=
  prodSet5_indep (prodSet5_indep (node14.indep 3) (node89.indep 5)) (node34.indep 1)
private lemma triple43_card : triple43.card = 5782952465223785536970959390393995579082788478093920735549760432117189877082415649242368 := by
  have hc := prodSet5_3_card (node14.reg 3) (node89.reg 5) (node34.reg 1)
  rw [node14_cards.2.2.2.1, node89_cards.2.2.2.2.2.1, node34_cards.2.1] at hc
  exact hc
noncomputable def triple44 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node52.reg 5) (node89.reg 6)) (node76.reg 3)
private lemma triple44_indep : IsIndep5 35 triple44 :=
  prodSet5_indep (prodSet5_indep (node52.indep 5) (node89.indep 6)) (node76.indep 3)
private lemma triple44_card : triple44.card = 1205596616311280982411001361987369224193780844299970957858674313307142262900310379544576 := by
  have hc := prodSet5_3_card (node52.reg 5) (node89.reg 6) (node76.reg 3)
  rw [node52_cards.2.2.2.2.2.1, node89_cards.2.2.2.2.2.2, node76_cards.2.2.2.1] at hc
  exact hc
noncomputable def triple45 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node60.reg 6)) (node69.reg 2)
private lemma triple45_indep : IsIndep5 35 triple45 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node60.indep 6)) (node69.indep 2)
private lemma triple45_card : triple45.card = 5693305846403578248279006518627743337277083001766627834142933627969632790329860990034688 := by
  have hc := prodSet5_3_card (node14.reg 1) (node60.reg 6) (node69.reg 2)
  rw [node14_cards.2.1, node60_cards.2.2.2.2.2.2, node69_cards.2.2.1] at hc
  exact hc
noncomputable def triple46 : Finset (Fin 35 → V5) :=
  prodSet5 (prodSet5 (node14.reg 1) (node60.reg 0)) (node69.reg 2)
private lemma triple46_indep : IsIndep5 35 triple46 :=
  prodSet5_indep (prodSet5_indep (node14.indep 1) (node60.indep 0)) (node69.indep 2)
private lemma triple46_card : triple46.card = 63515563689174796801304686851971425034396492878916730240192966914740434615301439353410157 := by
  have hc := prodSet5_3_card (node14.reg 1) (node60.reg 0) (node69.reg 2)
  rw [node14_cards.2.1, node60_cards.1, node69_cards.2.2.1] at hc
  exact hc

noncomputable def tmpl0 : Finset (Fin 35 → V5) := ((((((((((((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) ∪ triple8) ∪ triple9) ∪ triple10) ∪ triple11) ∪ triple12) ∪ triple13) ∪ triple14) ∪ triple15) ∪ triple16)
private lemma tmpl0_indep_card : IsIndep5 35 tmpl0 ∧ tmpl0.card = 576232045389217467841463240090398490941935404610773005601432777781577587369210762206994759 := by
  have hi0 := triple0_indep; have hc0 := triple0_card
  have hs1 : Sep5 35 triple0 triple1 := triple_sep_1 (node89.sep 0 5 rfl)
  have hi1 := hi0.union triple1_indep hs1
  have hc1 := (card_union_of_sep5 hs1).trans (by rw [hc0, triple1_card])
  have hs2 : Sep5 35 (triple0 ∪ triple1) triple2 := (triple_sep_2 (node62.sep 0 6 rfl)).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node89_frame.trans node95_frame.symm) (by decide) rfl))
  have hi2 := hi1.union triple2_indep hs2
  have hc2 := (card_union_of_sep5 hs2).trans (by rw [hc1, triple2_card])
  have hs3 : Sep5 35 ((triple0 ∪ triple1) ∪ triple2) triple3 := ((triple_sep_2 (node62.sep 0 5 rfl)).union_left (triple_sep_2 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node69_frame.trans node62_frame.symm) (by decide) rfl))).union_left (triple_sep_1 nsep_95_2_99_3)
  have hi3 := hi2.union triple3_indep hs3
  have hc3 := (card_union_of_sep5 hs3).trans (by rw [hc2, triple3_card])
  have hs4 : Sep5 35 (((triple0 ∪ triple1) ∪ triple2) ∪ triple3) triple4 := (((triple_sep_1 (node89.sep 0 6 rfl)).union_left (triple_sep_2 nsep_69_2_76_3)).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl))
  have hi4 := hi3.union triple4_indep hs4
  have hc4 := (card_union_of_sep5 hs4).trans (by rw [hc3, triple4_card])
  have hs5 : Sep5 35 ((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) triple5 := ((((triple_sep_2 (node62.sep 0 5 rfl)).union_left (triple_sep_1 (node89.sep 5 0 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))
  have hi5 := hi4.union triple5_indep hs5
  have hc5 := (card_union_of_sep5 hs5).trans (by rw [hc4, triple5_card])
  have hs6 : Sep5 35 (((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) triple6 := (((((triple_sep_1 (node89.sep 0 5 rfl)).union_left (triple_sep_2 (nsep_42_1_69_2).symm)).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_1 (node89.sep 0 5 rfl))
  have hi6 := hi5.union triple6_indep hs6
  have hc6 := (card_union_of_sep5 hs6).trans (by rw [hc5, triple6_card])
  have hs7 : Sep5 35 ((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) triple7 := ((((((triple_sep_1 (node89.sep 0 5 rfl)).union_left (triple_sep_2 nsep_69_2_76_3)).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_1 (node89.sep 0 5 rfl))).union_left (triple_sep_2 nsep_42_1_76_3)
  have hi7 := hi6.union triple7_indep hs7
  have hc7 := (card_union_of_sep5 hs7).trans (by rw [hc6, triple7_card])
  have hs8 : Sep5 35 (((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) triple8 := (((((((triple_sep_2 (node62.sep 0 6 rfl)).union_left (triple_sep_1 (node89.sep 5 0 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))
  have hi8 := hi7.union triple8_indep hs8
  have hc8 := (card_union_of_sep5 hs8).trans (by rw [hc7, triple8_card])
  have hs9 : Sep5 35 ((((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) ∪ triple8) triple9 := ((((((((triple_sep_1 (node89.sep 0 6 rfl)).union_left (triple_sep_2 (nsep_42_1_69_2).symm)).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_1 (node89.sep 0 6 rfl))
  have hi9 := hi8.union triple9_indep hs9
  have hc9 := (card_union_of_sep5 hs9).trans (by rw [hc8, triple9_card])
  have hs10 : Sep5 35 (((((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) ∪ triple8) ∪ triple9) triple10 := (((((((((triple_sep_1 (node89.sep 0 6 rfl)).union_left (triple_sep_2 nsep_69_2_76_3)).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_1 (node89.sep 0 6 rfl))).union_left (triple_sep_2 nsep_42_1_76_3)
  have hi10 := hi9.union triple10_indep hs10
  have hc10 := (card_union_of_sep5 hs10).trans (by rw [hc9, triple10_card])
  have hs11 : Sep5 35 ((((((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) ∪ triple8) ∪ triple9) ∪ triple10) triple11 := ((((((((((triple_sep_0 (node14.sep 0 5 rfl)).union_left (triple_sep_0 (node14.sep 0 5 rfl))).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_0 (node14.sep 2 5 rfl))).union_left (triple_sep_0 (node14.sep 2 5 rfl))).union_left (triple_sep_0 (node14.sep 2 5 rfl))).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node101_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node101_frame.symm) (by decide) rfl))
  have hi11 := hi10.union triple11_indep hs11
  have hc11 := (card_union_of_sep5 hs11).trans (by rw [hc10, triple11_card])
  have hs12 : Sep5 35 (((((((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) ∪ triple8) ∪ triple9) ∪ triple10) ∪ triple11) triple12 := (((((((((((triple_sep_0 (node14.sep 0 5 rfl)).union_left (triple_sep_0 (node14.sep 0 5 rfl))).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_0 (node14.sep 2 5 rfl))).union_left (triple_sep_0 (node14.sep 2 5 rfl))).union_left (triple_sep_0 (node14.sep 2 5 rfl))).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node62_frame.trans node42_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl))).union_left (triple_sep_1 nsep_101_1_99_3)
  have hi12 := hi11.union triple12_indep hs12
  have hc12 := (card_union_of_sep5 hs12).trans (by rw [hc11, triple12_card])
  have hs13 : Sep5 35 ((((((((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) ∪ triple8) ∪ triple9) ∪ triple10) ∪ triple11) ∪ triple12) triple13 := ((((((((((((triple_sep_0 (node14.sep 0 5 rfl)).union_left (triple_sep_0 (node14.sep 0 5 rfl))).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_0 (node14.sep 2 5 rfl))).union_left (triple_sep_0 (node14.sep 2 5 rfl))).union_left (triple_sep_0 (node14.sep 2 5 rfl))).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl))).union_left (triple_sep_1 nsep_101_1_99_3)).union_left (triple_sep_2 nsep_42_1_76_3)
  have hi13 := hi12.union triple13_indep hs13
  have hc13 := (card_union_of_sep5 hs13).trans (by rw [hc12, triple13_card])
  have hs14 : Sep5 35 (((((((((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) ∪ triple8) ∪ triple9) ∪ triple10) ∪ triple11) ∪ triple12) ∪ triple13) triple14 := (((((((((((((triple_sep_0 (node14.sep 0 6 rfl)).union_left (triple_sep_0 (node14.sep 0 6 rfl))).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node62_frame.trans node85_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node101_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node101_frame.symm) (by decide) rfl))).union_left (triple_sep_0 (node14.sep 3 6 rfl))).union_left (triple_sep_0 (node14.sep 3 6 rfl))).union_left (triple_sep_0 (node14.sep 3 6 rfl))).union_left (triple_sep_2 (nsep_85_2_76_3).symm)).union_left (triple_sep_1 (nsep_101_1_99_3).symm)).union_left (triple_sep_1 (nsep_101_1_99_3).symm)
  have hi14 := hi13.union triple14_indep hs14
  have hc14 := (card_union_of_sep5 hs14).trans (by rw [hc13, triple14_card])
  have hs15 : Sep5 35 ((((((((((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) ∪ triple8) ∪ triple9) ∪ triple10) ∪ triple11) ∪ triple12) ∪ triple13) ∪ triple14) triple15 := ((((((((((((((triple_sep_0 (node14.sep 0 6 rfl)).union_left (triple_sep_0 (node14.sep 0 6 rfl))).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_2 (node62.sep 5 0 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node89_frame.trans node91_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node89_frame.trans node91_frame.symm) (by decide) rfl))).union_left (triple_sep_0 (node14.sep 3 6 rfl))).union_left (triple_sep_0 (node14.sep 3 6 rfl))).union_left (triple_sep_0 (node14.sep 3 6 rfl))).union_left (triple_sep_1 nsep_101_1_91_2)).union_left (triple_sep_1 (nsep_91_2_99_3).symm)).union_left (triple_sep_1 (nsep_91_2_99_3).symm)).union_left (triple_sep_1 nsep_101_1_91_2)
  have hi15 := hi14.union triple15_indep hs15
  have hc15 := (card_union_of_sep5 hs15).trans (by rw [hc14, triple15_card])
  have hs16 : Sep5 35 (((((((((((((((triple0 ∪ triple1) ∪ triple2) ∪ triple3) ∪ triple4) ∪ triple5) ∪ triple6) ∪ triple7) ∪ triple8) ∪ triple9) ∪ triple10) ∪ triple11) ∪ triple12) ∪ triple13) ∪ triple14) ∪ triple15) triple16 := (((((((((((((((triple_sep_0 (node14.sep 0 6 rfl)).union_left (triple_sep_0 (node14.sep 0 6 rfl))).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node62_frame.trans node69_frame.symm) (by decide) rfl))).union_left (triple_sep_2 nsep_42_1_69_2)).union_left (triple_sep_2 (nsep_69_2_76_3).symm)).union_left (triple_sep_0 (node14.sep 3 6 rfl))).union_left (triple_sep_0 (node14.sep 3 6 rfl))).union_left (triple_sep_0 (node14.sep 3 6 rfl))).union_left (triple_sep_1 nsep_101_1_99_3)).union_left (triple_sep_2 nsep_42_1_69_2)).union_left (triple_sep_2 (nsep_69_2_76_3).symm)).union_left (triple_sep_1 nsep_101_1_99_3)).union_left (triple_sep_1 nsep_91_2_99_3)
  have hi16 := hi15.union triple16_indep hs16
  have hc16 := (card_union_of_sep5 hs16).trans (by rw [hc15, triple16_card])
  exact ⟨hi16, hc16⟩

noncomputable def tmpl1 : Finset (Fin 35 → V5) := (((triple17 ∪ triple18) ∪ triple19) ∪ triple20)
private lemma tmpl1_indep_card : IsIndep5 35 tmpl1 ∧ tmpl1.card = 34532496602215319865590271598278142435932493969206398118113540471031240223792478041871048 := by
  have hi0 := triple17_indep; have hc0 := triple17_card
  have hs1 : Sep5 35 triple17 triple18 := triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl)
  have hi1 := hi0.union triple18_indep hs1
  have hc1 := (card_union_of_sep5 hs1).trans (by rw [hc0, triple18_card])
  have hs2 : Sep5 35 (triple17 ∪ triple18) triple19 := (triple_sep_0 (node14.sep 1 6 rfl)).union_left (triple_sep_0 (node14.sep 1 6 rfl))
  have hi2 := hi1.union triple19_indep hs2
  have hc2 := (card_union_of_sep5 hs2).trans (by rw [hc1, triple19_card])
  have hs3 : Sep5 35 ((triple17 ∪ triple18) ∪ triple19) triple20 := ((triple_sep_0 (node14.sep 1 6 rfl)).union_left (triple_sep_0 (node14.sep 1 6 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl))
  have hi3 := hi2.union triple20_indep hs3
  have hc3 := (card_union_of_sep5 hs3).trans (by rw [hc2, triple20_card])
  exact ⟨hi3, hc3⟩

noncomputable def tmpl2 : Finset (Fin 35 → V5) := (((triple21 ∪ triple22) ∪ triple23) ∪ triple24)
private lemma tmpl2_indep_card : IsIndep5 35 tmpl2 ∧ tmpl2.card = 34532496602215319865590271598278142435932493969206398118113540471031240223792478041871048 := by
  have hi0 := triple21_indep; have hc0 := triple21_card
  have hs1 : Sep5 35 triple21 triple22 := triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node105_frame.trans node89_frame.symm) (by decide) rfl)
  have hi1 := hi0.union triple22_indep hs1
  have hc1 := (card_union_of_sep5 hs1).trans (by rw [hc0, triple22_card])
  have hs2 : Sep5 35 (triple21 ∪ triple22) triple23 := (triple_sep_0 (node14.sep 1 5 rfl)).union_left (triple_sep_0 (node14.sep 1 5 rfl))
  have hi2 := hi1.union triple23_indep hs2
  have hc2 := (card_union_of_sep5 hs2).trans (by rw [hc1, triple23_card])
  have hs3 : Sep5 35 ((triple21 ∪ triple22) ∪ triple23) triple24 := ((triple_sep_0 (node14.sep 1 5 rfl)).union_left (triple_sep_0 (node14.sep 1 5 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl))
  have hi3 := hi2.union triple24_indep hs3
  have hc3 := (card_union_of_sep5 hs3).trans (by rw [hc2, triple24_card])
  exact ⟨hi3, hc3⟩

noncomputable def tmpl3 : Finset (Fin 35 → V5) := ((((triple25 ∪ triple26) ∪ triple27) ∪ triple28) ∪ triple29)
private lemma tmpl3_indep_card : IsIndep5 35 tmpl3 ∧ tmpl3.card = 261460578312803931538371158703964863692788269125907027136837519578392793918336550954169224 := by
  have hi0 := triple25_indep; have hc0 := triple25_card
  have hs1 : Sep5 35 triple25 triple26 := triple_sep_2 (nsep_42_1_76_3).symm
  have hi1 := hi0.union triple26_indep hs1
  have hc1 := (card_union_of_sep5 hs1).trans (by rw [hc0, triple26_card])
  have hs2 : Sep5 35 (triple25 ∪ triple26) triple27 := (triple_sep_0 (node14.sep 1 3 rfl)).union_left (triple_sep_0 (node14.sep 1 3 rfl))
  have hi2 := hi1.union triple27_indep hs2
  have hc2 := (card_union_of_sep5 hs2).trans (by rw [hc1, triple27_card])
  have hs3 : Sep5 35 ((triple25 ∪ triple26) ∪ triple27) triple28 := ((triple_sep_0 (node14.sep 1 3 rfl)).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_2 (node62.sep 0 6 rfl))
  have hi3 := hi2.union triple28_indep hs3
  have hc3 := (card_union_of_sep5 hs3).trans (by rw [hc2, triple28_card])
  have hs4 : Sep5 35 (((triple25 ∪ triple26) ∪ triple27) ∪ triple28) triple29 := (((triple_sep_0 (node14.sep 1 3 rfl)).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_1 (node89.sep 0 5 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node95_frame.trans node89_frame.symm) (by decide) rfl))
  have hi4 := hi3.union triple29_indep hs4
  have hc4 := (card_union_of_sep5 hs4).trans (by rw [hc3, triple29_card])
  exact ⟨hi4, hc4⟩

noncomputable def tmpl4 : Finset (Fin 35 → V5) := ((((triple30 ∪ triple31) ∪ triple32) ∪ triple33) ∪ triple34)
private lemma tmpl4_indep_card : IsIndep5 35 tmpl4 ∧ tmpl4.card = 220404835948222172920789428439871652625735282545773413353247324956634004526654299891918661 := by
  have hi0 := triple30_indep; have hc0 := triple30_card
  have hs1 : Sep5 35 triple30 triple31 := triple_sep_2 (nsep_42_1_69_2).symm
  have hi1 := hi0.union triple31_indep hs1
  have hc1 := (card_union_of_sep5 hs1).trans (by rw [hc0, triple31_card])
  have hs2 : Sep5 35 (triple30 ∪ triple31) triple32 := (triple_sep_0 (node14.sep 1 2 rfl)).union_left (triple_sep_0 (node14.sep 1 2 rfl))
  have hi2 := hi1.union triple32_indep hs2
  have hc2 := (card_union_of_sep5 hs2).trans (by rw [hc1, triple32_card])
  have hs3 : Sep5 35 ((triple30 ∪ triple31) ∪ triple32) triple33 := ((triple_sep_0 (node14.sep 1 2 rfl)).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_2 (node62.sep 0 6 rfl))
  have hi3 := hi2.union triple33_indep hs3
  have hc3 := (card_union_of_sep5 hs3).trans (by rw [hc2, triple33_card])
  have hs4 : Sep5 35 (((triple30 ∪ triple31) ∪ triple32) ∪ triple33) triple34 := (((triple_sep_0 (node14.sep 1 2 rfl)).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_1 (node89.sep 0 5 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node95_frame.trans node89_frame.symm) (by decide) rfl))
  have hi4 := hi3.union triple34_indep hs4
  have hc4 := (card_union_of_sep5 hs4).trans (by rw [hc3, triple34_card])
  exact ⟨hi4, hc4⟩

noncomputable def tmpl5 : Finset (Fin 35 → V5) := (((((((((triple35 ∪ triple36) ∪ triple37) ∪ triple38) ∪ triple39) ∪ triple40) ∪ triple41) ∪ triple42) ∪ triple43) ∪ triple44)
private lemma tmpl5_indep_card : IsIndep5 35 tmpl5 ∧ tmpl5.card = 116019928505850727690565049402166793518524640992046363017492155778037275771382834433076290 := by
  have hi0 := triple35_indep; have hc0 := triple35_card
  have hs1 : Sep5 35 triple35 triple36 := triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)
  have hi1 := hi0.union triple36_indep hs1
  have hc1 := (card_union_of_sep5 hs1).trans (by rw [hc0, triple36_card])
  have hs2 : Sep5 35 (triple35 ∪ triple36) triple37 := (triple_sep_2 (nsep_69_2_76_3).symm).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))
  have hi2 := hi1.union triple37_indep hs2
  have hc2 := (card_union_of_sep5 hs2).trans (by rw [hc1, triple37_card])
  have hs3 : Sep5 35 ((triple35 ∪ triple36) ∪ triple37) triple38 := ((triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))
  have hi3 := hi2.union triple38_indep hs3
  have hc3 := (card_union_of_sep5 hs3).trans (by rw [hc2, triple38_card])
  have hs4 : Sep5 35 (((triple35 ∪ triple36) ∪ triple37) ∪ triple38) triple39 := (((triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl)).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_1 nsep_105_1_99_3)
  have hi4 := hi3.union triple39_indep hs4
  have hc4 := (card_union_of_sep5 hs4).trans (by rw [hc3, triple39_card])
  have hs5 : Sep5 35 ((((triple35 ∪ triple36) ∪ triple37) ∪ triple38) ∪ triple39) triple40 := ((((triple_sep_2 (nsep_34_1_76_3).symm).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node62_frame.trans node34_frame.symm) (by decide) rfl))
  have hi5 := hi4.union triple40_indep hs5
  have hc5 := (card_union_of_sep5 hs5).trans (by rw [hc4, triple40_card])
  have hs6 : Sep5 35 (((((triple35 ∪ triple36) ∪ triple37) ∪ triple38) ∪ triple39) ∪ triple40) triple41 := (((((triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))
  have hi6 := hi5.union triple41_indep hs6
  have hc6 := (card_union_of_sep5 hs6).trans (by rw [hc5, triple41_card])
  have hs7 : Sep5 35 ((((((triple35 ∪ triple36) ∪ triple37) ∪ triple38) ∪ triple39) ∪ triple40) ∪ triple41) triple42 := ((((((triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl)).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_1 nsep_105_1_99_3)
  have hi7 := hi6.union triple42_indep hs7
  have hc7 := (card_union_of_sep5 hs7).trans (by rw [hc6, triple42_card])
  have hs8 : Sep5 35 (((((((triple35 ∪ triple36) ∪ triple37) ∪ triple38) ∪ triple39) ∪ triple40) ∪ triple41) ∪ triple42) triple43 := (((((((triple_sep_2 (nsep_34_1_76_3).symm).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node62_frame.trans node34_frame.symm) (by decide) rfl))
  have hi8 := hi7.union triple43_indep hs8
  have hc8 := (card_union_of_sep5 hs8).trans (by rw [hc7, triple43_card])
  have hs9 : Sep5 35 ((((((((triple35 ∪ triple36) ∪ triple37) ∪ triple38) ∪ triple39) ∪ triple40) ∪ triple41) ∪ triple42) ∪ triple43) triple44 := ((((((((triple_sep_0 (node52.sep 0 5 rfl)).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_2 nsep_69_2_76_3)).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_2 nsep_34_1_76_3)).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_2 nsep_34_1_76_3)
  have hi9 := hi8.union triple44_indep hs9
  have hc9 := (card_union_of_sep5 hs9).trans (by rw [hc8, triple44_card])
  exact ⟨hi9, hc9⟩

noncomputable def tmpl6 : Finset (Fin 35 → V5) := (((((((((triple35 ∪ triple36) ∪ triple38) ∪ triple39) ∪ triple40) ∪ triple41) ∪ triple42) ∪ triple43) ∪ triple44) ∪ triple45)
private lemma tmpl6_indep_card : IsIndep5 35 tmpl6 ∧ tmpl6.card = 115865443149529075561016696808361527432061126565212121464244695039705214404428568093733762 := by
  have hi0 := triple35_indep; have hc0 := triple35_card
  have hs1 : Sep5 35 triple35 triple36 := triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)
  have hi1 := hi0.union triple36_indep hs1
  have hc1 := (card_union_of_sep5 hs1).trans (by rw [hc0, triple36_card])
  have hs2 : Sep5 35 (triple35 ∪ triple36) triple38 := (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)).union_left (triple_sep_0 (node14.sep 1 2 rfl))
  have hi2 := hi1.union triple38_indep hs2
  have hc2 := (card_union_of_sep5 hs2).trans (by rw [hc1, triple38_card])
  have hs3 : Sep5 35 ((triple35 ∪ triple36) ∪ triple38) triple39 := ((triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl)).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_1 nsep_105_1_99_3)
  have hi3 := hi2.union triple39_indep hs3
  have hc3 := (card_union_of_sep5 hs3).trans (by rw [hc2, triple39_card])
  have hs4 : Sep5 35 (((triple35 ∪ triple36) ∪ triple38) ∪ triple39) triple40 := (((triple_sep_2 (nsep_34_1_76_3).symm).union_left (triple_sep_0 (node14.sep 1 2 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node62_frame.trans node34_frame.symm) (by decide) rfl))
  have hi4 := hi3.union triple40_indep hs4
  have hc4 := (card_union_of_sep5 hs4).trans (by rw [hc3, triple40_card])
  have hs5 : Sep5 35 ((((triple35 ∪ triple36) ∪ triple38) ∪ triple39) ∪ triple40) triple41 := ((((triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))
  have hi5 := hi4.union triple41_indep hs5
  have hc5 := (card_union_of_sep5 hs5).trans (by rw [hc4, triple41_card])
  have hs6 : Sep5 35 (((((triple35 ∪ triple36) ∪ triple38) ∪ triple39) ∪ triple40) ∪ triple41) triple42 := (((((triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl)).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_1 nsep_105_1_99_3)
  have hi6 := hi5.union triple42_indep hs6
  have hc6 := (card_union_of_sep5 hs6).trans (by rw [hc5, triple42_card])
  have hs7 : Sep5 35 ((((((triple35 ∪ triple36) ∪ triple38) ∪ triple39) ∪ triple40) ∪ triple41) ∪ triple42) triple43 := ((((((triple_sep_2 (nsep_34_1_76_3).symm).union_left (triple_sep_0 (node14.sep 1 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_0 (node14.sep 2 3 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node62_frame.trans node34_frame.symm) (by decide) rfl))
  have hi7 := hi6.union triple43_indep hs7
  have hc7 := (card_union_of_sep5 hs7).trans (by rw [hc6, triple43_card])
  have hs8 : Sep5 35 (((((((triple35 ∪ triple36) ∪ triple38) ∪ triple39) ∪ triple40) ∪ triple41) ∪ triple42) ∪ triple43) triple44 := (((((((triple_sep_0 (node52.sep 0 5 rfl)).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_2 nsep_34_1_76_3)).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl))).union_left (triple_sep_2 nsep_34_1_76_3)
  have hi8 := hi7.union triple44_indep hs8
  have hc8 := (card_union_of_sep5 hs8).trans (by rw [hc7, triple44_card])
  have hs9 : Sep5 35 ((((((((triple35 ∪ triple36) ∪ triple38) ∪ triple39) ∪ triple40) ∪ triple41) ∪ triple42) ∪ triple43) ∪ triple44) triple45 := ((((((((triple_sep_2 (nsep_69_2_76_3).symm).union_left (triple_sep_2 nsep_42_1_69_2)).union_left (triple_sep_0 (node14.sep 2 1 rfl))).union_left (triple_sep_0 (node14.sep 2 1 rfl))).union_left (triple_sep_0 (node14.sep 2 1 rfl))).union_left (triple_sep_0 (node14.sep 3 1 rfl))).union_left (triple_sep_0 (node14.sep 3 1 rfl))).union_left (triple_sep_0 (node14.sep 3 1 rfl))).union_left (triple_sep_2 (nsep_69_2_76_3).symm)
  have hi9 := hi8.union triple45_indep hs9
  have hc9 := (card_union_of_sep5 hs9).trans (by rw [hc8, triple45_card])
  exact ⟨hi9, hc9⟩

noncomputable def tmpl7 : Finset (Fin 35 → V5) := ((((triple31 ∪ triple32) ∪ triple33) ∪ triple34) ∪ triple46)
private lemma tmpl7_indep_card : IsIndep5 35 tmpl7 ∧ tmpl7.card = 220570771698593770568192286881588149573189295552397371099452792522639102652262959430658053 := by
  have hi0 := triple31_indep; have hc0 := triple31_card
  have hs1 : Sep5 35 triple31 triple32 := triple_sep_0 (node14.sep 1 2 rfl)
  have hi1 := hi0.union triple32_indep hs1
  have hc1 := (card_union_of_sep5 hs1).trans (by rw [hc0, triple32_card])
  have hs2 : Sep5 35 (triple31 ∪ triple32) triple33 := (triple_sep_0 (node14.sep 1 2 rfl)).union_left (triple_sep_2 (node62.sep 0 6 rfl))
  have hi2 := hi1.union triple33_indep hs2
  have hc2 := (card_union_of_sep5 hs2).trans (by rw [hc1, triple33_card])
  have hs3 : Sep5 35 ((triple31 ∪ triple32) ∪ triple33) triple34 := ((triple_sep_0 (node14.sep 1 2 rfl)).union_left (triple_sep_1 (node89.sep 0 5 rfl))).union_left (triple_sep_1 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node95_frame.trans node89_frame.symm) (by decide) rfl))
  have hi3 := hi2.union triple34_indep hs3
  have hc3 := (card_union_of_sep5 hs3).trans (by rw [hc2, triple34_card])
  have hs4 : Sep5 35 (((triple31 ∪ triple32) ∪ triple33) ∪ triple34) triple46 := (((triple_sep_2 nsep_42_1_69_2).union_left (triple_sep_0 (node14.sep 2 1 rfl))).union_left (triple_sep_0 (node14.sep 2 1 rfl))).union_left (triple_sep_0 (node14.sep 2 1 rfl))
  have hi4 := hi3.union triple46_indep hs4
  have hc4 := (card_union_of_sep5 hs4).trans (by rw [hc3, triple46_card])
  exact ⟨hi4, hc4⟩

private lemma tsep_0_1 : Sep5 35 tmpl0 tmpl1 := by
  dsimp only [tmpl0, tmpl1]
  exact (((((((((((((((((((triple_sep_2 (node62.sep 0 6 rfl)).union_right (triple_sep_1 (node89.sep 0 6 rfl))).union_right (triple_sep_0 (node14.sep 0 6 rfl))).union_right (triple_sep_0 (node14.sep 0 6 rfl))).union_left ((((triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)).union_right (triple_sep_2 (nsep_42_1_69_2).symm)).union_right (triple_sep_0 (node14.sep 0 6 rfl))).union_right (triple_sep_0 (node14.sep 0 6 rfl)))).union_left ((((triple_sep_1 (nsep_105_1_95_2).symm).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node62_frame.trans node42_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 6 rfl))).union_right (triple_sep_0 (node14.sep 1 6 rfl)))).union_left ((((triple_sep_1 (nsep_105_1_99_3).symm).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 6 rfl))).union_right (triple_sep_0 (node14.sep 1 6 rfl)))).union_left ((((triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)).union_right (triple_sep_2 (nsep_42_1_76_3).symm)).union_right (triple_sep_0 (node14.sep 1 6 rfl))).union_right (triple_sep_0 (node14.sep 1 6 rfl)))).union_left ((((triple_sep_0 (node14.sep 2 1 rfl)).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node62_frame.trans node34_frame.symm) (by decide) rfl))).union_right (triple_sep_1 (node89.sep 0 6 rfl)))).union_left ((((triple_sep_0 (node14.sep 2 1 rfl)).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node101_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node42_frame.trans node62_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 2 1 rfl)).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node101_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node76_frame.trans node62_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 6 rfl))).union_right (triple_sep_0 (node14.sep 3 6 rfl)))).union_left ((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 6 rfl))).union_right (triple_sep_0 (node14.sep 3 6 rfl)))).union_left ((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 6 rfl))).union_right (triple_sep_0 (node14.sep 3 6 rfl)))).union_left ((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_2 (nsep_34_1_76_3).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_1 (nsep_101_1_99_3).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_1 (nsep_101_1_99_3).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 6 1 rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_2 (nsep_34_1_85_2).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 6 1 rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_1 (nsep_101_1_91_2).symm)).union_right (triple_sep_2 (node62.sep 0 6 rfl)))).union_left ((((triple_sep_0 (node14.sep 6 1 rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_1 (nsep_101_1_99_3).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl)))

private lemma tsep_0_2 : Sep5 35 tmpl0 tmpl2 := by
  dsimp only [tmpl0, tmpl2]
  exact (((((((((((((((((((triple_sep_2 (node62.sep 0 5 rfl)).union_right (triple_sep_1 (node89.sep 0 5 rfl))).union_right (triple_sep_0 (node14.sep 0 5 rfl))).union_right (triple_sep_0 (node14.sep 0 5 rfl))).union_left ((((triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)).union_right (triple_sep_2 (nsep_42_1_69_2).symm)).union_right (triple_sep_0 (node14.sep 0 5 rfl))).union_right (triple_sep_0 (node14.sep 0 5 rfl)))).union_left ((((triple_sep_1 (nsep_105_1_95_2).symm).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node95_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 5 rfl))).union_right (triple_sep_0 (node14.sep 1 5 rfl)))).union_left ((((triple_sep_1 (nsep_105_1_99_3).symm).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node62_frame.trans node42_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 5 rfl))).union_right (triple_sep_0 (node14.sep 1 5 rfl)))).union_left ((((triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl)).union_right (triple_sep_2 (nsep_42_1_76_3).symm)).union_right (triple_sep_0 (node14.sep 1 5 rfl))).union_right (triple_sep_0 (node14.sep 1 5 rfl)))).union_left ((((triple_sep_0 (node14.sep 2 1 rfl)).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_0 (node14.sep 2 5 rfl))).union_right (triple_sep_0 (node14.sep 2 5 rfl)))).union_left ((((triple_sep_0 (node14.sep 2 1 rfl)).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_0 (node14.sep 2 5 rfl))).union_right (triple_sep_0 (node14.sep 2 5 rfl)))).union_left ((((triple_sep_0 (node14.sep 2 1 rfl)).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_0 (node14.sep 2 5 rfl))).union_right (triple_sep_0 (node14.sep 2 5 rfl)))).union_left ((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node62_frame.trans node34_frame.symm) (by decide) rfl))).union_right (triple_sep_1 (node89.sep 0 6 rfl)))).union_left ((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node101_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node42_frame.trans node62_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node101_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node76_frame.trans node62_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_2 (nsep_34_1_76_3).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_1 (nsep_101_1_99_3).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_1 (nsep_101_1_99_3).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 6 1 rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_2 (nsep_34_1_85_2).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((triple_sep_0 (node14.sep 6 1 rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_1 (nsep_101_1_91_2).symm)).union_right (triple_sep_2 (node62.sep 0 6 rfl)))).union_left ((((triple_sep_0 (node14.sep 6 1 rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_1 (nsep_101_1_99_3).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl)))

private lemma tsep_1_3 : Sep5 35 tmpl1 tmpl3 := by
  dsimp only [tmpl1, tmpl3]
  exact (((((((triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)).union_right (triple_sep_1 nsep_105_1_99_3)).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_left (((((triple_sep_1 (node89.sep 6 0 rfl)).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl)))).union_left (((((triple_sep_0 (node14.sep 6 1 rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl)))).union_left (((((triple_sep_0 (node14.sep 6 1 rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl)))

private lemma tsep_1_5 : Sep5 35 tmpl1 tmpl5 := by
  dsimp only [tmpl1, tmpl5]
  exact ((((((((((((triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl)).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node62_frame.trans node42_frame.symm) (by decide) rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left ((((((((((triple_sep_2 nsep_42_1_76_3).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl))).union_right (triple_sep_2 nsep_42_1_69_2)).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_2 nsep_42_1_76_3))).union_left ((((((((((triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node34_frame.trans node62_frame.symm) (by decide) rfl))).union_right (triple_sep_1 nsep_101_1_99_3)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node101_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((((((((triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_0 (node14.sep 6 1 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node62_frame.trans node34_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_0 (node14.sep 6 3 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)))

private lemma tsep_2_4 : Sep5 35 tmpl2 tmpl4 := by
  dsimp only [tmpl2, tmpl4]
  exact (((((((triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node62_frame.trans node69_frame.symm) (by decide) rfl)).union_right (triple_sep_1 nsep_105_1_95_2)).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_left (((((triple_sep_1 (node89.sep 5 0 rfl)).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node89_frame.trans node95_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl)))).union_left (((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl)))).union_left (((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl)))

private lemma tsep_2_5 : Sep5 35 tmpl2 tmpl5 := by
  dsimp only [tmpl2, tmpl5]
  exact ((((((((((((triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl)).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node62_frame.trans node42_frame.symm) (by decide) rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_left ((((((((((triple_sep_2 nsep_42_1_76_3).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl))).union_right (triple_sep_2 nsep_42_1_69_2)).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_2 nsep_42_1_76_3))).union_left ((((((((((triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node34_frame.trans node62_frame.symm) (by decide) rfl))).union_right (triple_sep_1 nsep_101_1_99_3)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node101_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((((((((triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node62_frame.trans node34_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)))

private lemma tsep_2_6 : Sep5 35 tmpl2 tmpl6 := by
  dsimp only [tmpl2, tmpl6]
  exact ((((((((((((triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl)).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node62_frame.trans node42_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node62_frame.trans node69_frame.symm) (by decide) rfl))).union_left ((((((((((triple_sep_2 nsep_42_1_76_3).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_2 nsep_42_1_76_3)).union_right (triple_sep_2 nsep_42_1_69_2))).union_left ((((((((((triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node34_frame.trans node62_frame.symm) (by decide) rfl))).union_right (triple_sep_1 nsep_101_1_99_3)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node101_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 6) (node101_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 5 1 rfl)))).union_left ((((((((((triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 5 1 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node89_frame.trans node99_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 1) (node62_frame.trans node34_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 5 1 rfl)))

private lemma tsep_2_7 : Sep5 35 tmpl2 tmpl7 := by
  dsimp only [tmpl2, tmpl7]
  exact (((((((triple_sep_1 nsep_105_1_95_2).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node62_frame.trans node69_frame.symm) (by decide) rfl))).union_left (((((triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node89_frame.trans node95_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_2 nsep_42_1_69_2))).union_left (((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 1 rfl)))).union_left (((((triple_sep_0 (node14.sep 5 1 rfl)).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 2 rfl))).union_right (triple_sep_0 (node14.sep 5 1 rfl)))

private lemma tsep_3_4 : Sep5 35 tmpl3 tmpl4 := by
  dsimp only [tmpl3, tmpl4]
  exact ((((((((triple_sep_2 (nsep_69_2_76_3).symm).union_right (triple_sep_2 (nsep_42_1_76_3).symm)).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_left (((((triple_sep_2 nsep_42_1_69_2).union_right (triple_sep_1 (nsep_95_2_99_3).symm)).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl)))).union_left (((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl)))).union_left (((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl)))).union_left (((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl)))

private lemma tsep_3_5 : Sep5 35 tmpl3 tmpl5 := by
  dsimp only [tmpl3, tmpl5]
  exact (((((((((((((triple_sep_1 (node89.sep 0 6 rfl)).union_right (triple_sep_2 (nsep_42_1_76_3).symm)).union_right (triple_sep_1 (node89.sep 0 6 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_1 (node89.sep 0 6 rfl))).union_left ((((((((((triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl)).union_right (triple_sep_1 (nsep_105_1_99_3).symm)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl)))).union_left ((((((((((triple_sep_1 (node89.sep 0 6 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_2 (node62.sep 0 6 rfl))).union_right (triple_sep_2 (node62.sep 0 5 rfl))).union_right (triple_sep_1 (node89.sep 0 5 rfl))).union_right (triple_sep_1 (node89.sep 0 6 rfl)))).union_left ((((((((((triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_1 (nsep_105_1_95_2).symm)).union_right (triple_sep_1 nsep_95_2_99_3)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node95_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)))).union_left ((((((((((triple_sep_2 nsep_85_2_76_3).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node85_frame.trans node62_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (nsep_34_1_85_2).symm)).union_right (triple_sep_2 nsep_85_2_76_3))

private lemma tsep_3_6 : Sep5 35 tmpl3 tmpl6 := by
  dsimp only [tmpl3, tmpl6]
  exact (((((((((((((triple_sep_1 (node89.sep 0 6 rfl)).union_right (triple_sep_2 (nsep_42_1_76_3).symm)).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_1 (node89.sep 0 6 rfl))).union_right (triple_sep_2 (nsep_69_2_76_3).symm)).union_left ((((((((((triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl)).union_right (triple_sep_1 (nsep_105_1_99_3).symm)).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node99_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_2 nsep_42_1_69_2))).union_left ((((((((((triple_sep_1 (node89.sep 0 6 rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_2 (node62.sep 0 6 rfl))).union_right (triple_sep_2 (node62.sep 0 5 rfl))).union_right (triple_sep_1 (node89.sep 0 5 rfl))).union_right (triple_sep_1 (node89.sep 0 6 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl)))).union_left ((((((((((triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_1 (nsep_105_1_95_2).symm)).union_right (triple_sep_1 nsep_95_2_99_3)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node95_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl)))).union_left ((((((((((triple_sep_2 nsep_85_2_76_3).union_right (triple_sep_0 (node14.sep 3 1 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node85_frame.trans node62_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (nsep_34_1_85_2).symm)).union_right (triple_sep_2 nsep_85_2_76_3)).union_right (triple_sep_0 (node14.sep 3 1 rfl)))

private lemma tsep_3_7 : Sep5 35 tmpl3 tmpl7 := by
  dsimp only [tmpl3, tmpl7]
  exact ((((((((triple_sep_2 (nsep_42_1_76_3).symm).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_2 (nsep_69_2_76_3).symm)).union_left (((((triple_sep_1 (nsep_95_2_99_3).symm).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_2 nsep_42_1_69_2))).union_left (((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl)))).union_left (((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl)))).union_left (((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl)))

private lemma tsep_4_5 : Sep5 35 tmpl4 tmpl5 := by
  dsimp only [tmpl4, tmpl5]
  exact (((((((((((((triple_sep_1 (node89.sep 0 6 rfl)).union_right (triple_sep_2 (nsep_42_1_69_2).symm)).union_right (triple_sep_1 (node89.sep 0 6 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_1 (node89.sep 0 6 rfl))).union_left ((((((((((triple_sep_2 nsep_42_1_76_3).union_right (triple_sep_1 (nsep_105_1_95_2).symm)).union_right (triple_sep_2 nsep_42_1_69_2)).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_0 (node14.sep 1 3 rfl))).union_right (triple_sep_2 nsep_42_1_76_3))).union_left ((((((((((triple_sep_1 (node89.sep 0 6 rfl)).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_2 (node62.sep 0 5 rfl))).union_right (triple_sep_2 (node62.sep 0 5 rfl))).union_right (triple_sep_1 (node89.sep 0 5 rfl))).union_right (triple_sep_0 (node14.sep 2 3 rfl))).union_right (triple_sep_0 (node14.sep 2 3 rfl))).union_right (triple_sep_0 (node14.sep 2 3 rfl))).union_right (triple_sep_1 (node89.sep 0 6 rfl)))).union_left ((((((((((triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_1 (nsep_105_1_95_2).symm)).union_right (triple_sep_1 nsep_95_2_99_3)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node95_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 2 3 rfl))).union_right (triple_sep_0 (node14.sep 2 3 rfl))).union_right (triple_sep_0 (node14.sep 2 3 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 6) (b := 3) (node62_frame.trans node76_frame.symm) (by decide) rfl)))).union_left ((((((((((triple_sep_2 nsep_85_2_76_3).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_0 (node14.sep 2 1 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 1) (node89_frame.trans node105_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 2) (b := 5) (node85_frame.trans node62_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (nsep_34_1_85_2).symm)).union_right (triple_sep_0 (node14.sep 2 3 rfl))).union_right (triple_sep_0 (node14.sep 2 3 rfl))).union_right (triple_sep_0 (node14.sep 2 3 rfl))).union_right (triple_sep_2 nsep_85_2_76_3))

private lemma tsep_6_7 : Sep5 35 tmpl6 tmpl7 := by
  dsimp only [tmpl6, tmpl7]
  exact (((((((((((((triple_sep_2 (nsep_42_1_76_3).symm).union_right (triple_sep_1 (node89.sep 6 0 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node76_frame.trans node62_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (nsep_85_2_76_3).symm)).union_right (triple_sep_2 (nsep_69_2_76_3).symm)).union_left (((((triple_sep_1 nsep_105_1_95_2).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_2 nsep_42_1_69_2))).union_left (((((triple_sep_0 (node14.sep 2 1 rfl)).union_right (triple_sep_2 (node62.sep 5 0 rfl))).union_right (triple_sep_1 nsep_105_1_95_2)).union_right (triple_sep_1 (sep_of_sameFrame_outer_right (a := 1) (b := 5) (node105_frame.trans node89_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 2 1 rfl)))).union_left (((((triple_sep_0 (node14.sep 2 1 rfl)).union_right (triple_sep_2 (node62.sep 5 0 rfl))).union_right (triple_sep_1 (nsep_95_2_99_3).symm)).union_right (triple_sep_2 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node62_frame.trans node85_frame.symm) (by decide) rfl))).union_right (triple_sep_0 (node14.sep 2 1 rfl)))).union_left (((((triple_sep_0 (node14.sep 2 1 rfl)).union_right (triple_sep_1 (node89.sep 5 0 rfl))).union_right (triple_sep_1 (sep_of_sameFrame_outer_left (a := 5) (b := 2) (node89_frame.trans node95_frame.symm) (by decide) rfl))).union_right (triple_sep_2 nsep_34_1_85_2)).union_right (triple_sep_0 (node14.sep 2 1 rfl)))).union_left (((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl)))).union_left (((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl)))).union_left (((((triple_sep_0 (node14.sep 3 1 rfl)).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 2 rfl))).union_right (triple_sep_0 (node14.sep 3 1 rfl)))).union_left (((((triple_sep_2 (nsep_42_1_76_3).symm).union_right (triple_sep_1 (node89.sep 6 0 rfl))).union_right (triple_sep_2 (sep_of_sameFrame_outer_right (a := 3) (b := 6) (node76_frame.trans node62_frame.symm) (by decide) rfl))).union_right (triple_sep_2 (nsep_85_2_76_3).symm)).union_right (triple_sep_2 (nsep_69_2_76_3).symm))).union_left (((((triple_sep_2 (nsep_42_1_69_2).symm).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_0 (node14.sep 1 2 rfl))).union_right (triple_sep_1 (node60.sep 6 0 rfl)))


noncomputable def k4blk0 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl0 tmpl0) tmpl0) tmpl0
private lemma k4blk0_indep_card : IsIndep5 140 k4blk0 ∧ k4blk0.card = 110252799649573418251995447847816938595198897325955819950932166977955116851620745619938319024226766839499530770333587713800942276444563380364465036744176572023893349731696395484863980433615773294330180575672823571300126316084212897459572933693755255796821326287545495223869840478580144262050362146608632521079727705946691132049926370261804434824908520085822561 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl0_indep_card.1 tmpl0_indep_card.1) tmpl0_indep_card.1) tmpl0_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl0 tmpl0 tmpl0 tmpl0
  rw [tmpl0_indep_card.2] at hc
  exact hc
noncomputable def k4blk1 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl0 tmpl5) tmpl1) tmpl0
private lemma k4blk1_indep_card : IsIndep5 140 k4blk1 ∧ k4blk1.card = 1330317745865473191926936720382391775841792135912858252596800121893933134887615570012972545047281933695358102671650795749703132405844092944322202217045938550028078820775683847799755517794946502952922945230446118819310589818012490372770612422051659252956952118388293902969635434903855387712827030766866374424126525470576537334107597089718540711779961884965520 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl0_indep_card.1 tmpl5_indep_card.1) tmpl1_indep_card.1) tmpl0_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl0 tmpl5 tmpl1 tmpl0
  rw [tmpl0_indep_card.2, tmpl5_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk2 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl0 tmpl4) tmpl2) tmpl0
private lemma k4blk2_indep_card : IsIndep5 140 k4blk2 ∧ k4blk2.card = 2527225006191089226530722370503178367993658903081344568644226328528426904137583736039934557481790668558439751375976727382475126142586314926430865452655217905178465978802859895823783330260798238720775329924470282570005842028680564331562971249559052048053272632176189183480222633607678729336678437800646456350788396601791638110644224106925076076739129505668968 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl0_indep_card.1 tmpl4_indep_card.1) tmpl2_indep_card.1) tmpl0_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl0 tmpl4 tmpl2 tmpl0
  rw [tmpl0_indep_card.2, tmpl4_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk3 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl0 tmpl3) tmpl1) tmpl0
private lemma k4blk3_indep_card : IsIndep5 140 k4blk3 ∧ k4blk3.card = 2997981912704178026745069244972530539860766688019385073099137056742412510972946526470150689350971288947946608084215446193064447696464866208940370830666974400438583548039670140731572014188974115563389902149987520809440576248228534476793933393752682791359060215357383853535394052627754623229701591717516291889604437541948564715943160167483406666255498012302912 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl0_indep_card.1 tmpl3_indep_card.1) tmpl1_indep_card.1) tmpl0_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl0 tmpl3 tmpl1 tmpl0
  rw [tmpl0_indep_card.2, tmpl3_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk4 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl0 tmpl2) tmpl5) tmpl0
private lemma k4blk4_indep_card : IsIndep5 140 k4blk4 ∧ k4blk4.card = 1330317745865473191926936720382391775841792135912858252596800121893933134887615570012972545047281933695358102671650795749703132405844092944322202217045938550028078820775683847799755517794946502952922945230446118819310589818012490372770612422051659252956952118388293902969635434903855387712827030766866374424126525470576537334107597089718540711779961884965520 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl0_indep_card.1 tmpl2_indep_card.1) tmpl5_indep_card.1) tmpl0_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl0 tmpl2 tmpl5 tmpl0
  rw [tmpl0_indep_card.2, tmpl2_indep_card.2, tmpl5_indep_card.2] at hc
  exact hc
noncomputable def k4blk5 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl0 tmpl2) tmpl3) tmpl0
private lemma k4blk5_indep_card : IsIndep5 140 k4blk5 ∧ k4blk5.card = 2997981912704178026745069244972530539860766688019385073099137056742412510972946526470150689350971288947946608084215446193064447696464866208940370830666974400438583548039670140731572014188974115563389902149987520809440576248228534476793933393752682791359060215357383853535394052627754623229701591717516291889604437541948564715943160167483406666255498012302912 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl0_indep_card.1 tmpl2_indep_card.1) tmpl3_indep_card.1) tmpl0_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl0 tmpl2 tmpl3 tmpl0
  rw [tmpl0_indep_card.2, tmpl2_indep_card.2, tmpl3_indep_card.2] at hc
  exact hc
noncomputable def k4blk6 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl0 tmpl1) tmpl4) tmpl0
private lemma k4blk6_indep_card : IsIndep5 140 k4blk6 ∧ k4blk6.card = 2527225006191089226530722370503178367993658903081344568644226328528426904137583736039934557481790668558439751375976727382475126142586314926430865452655217905178465978802859895823783330260798238720775329924470282570005842028680564331562971249559052048053272632176189183480222633607678729336678437800646456350788396601791638110644224106925076076739129505668968 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl0_indep_card.1 tmpl1_indep_card.1) tmpl4_indep_card.1) tmpl0_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl0 tmpl1 tmpl4 tmpl0
  rw [tmpl0_indep_card.2, tmpl1_indep_card.2, tmpl4_indep_card.2] at hc
  exact hc
noncomputable def k4blk7 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl6 tmpl0) tmpl0) tmpl1
private lemma k4blk7_indep_card : IsIndep5 140 k4blk7 ∧ k4blk7.card = 1328546372501967965607919523651404955932992378550794193843128028568664552246260702363707735887374941446305610787425727364553440379830047823149201811764857209718583982018817965302882099048969505521666093007991277675354936969999044986478413085784343088393111083681564014755466121300187323759005903013582187386235927017948758955861716074273140715116434175296656 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl6_indep_card.1 tmpl0_indep_card.1) tmpl0_indep_card.1) tmpl1_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl6 tmpl0 tmpl0 tmpl1
  rw [tmpl6_indep_card.2, tmpl0_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk8 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl6 tmpl6) tmpl1) tmpl2
private lemma k4blk8_indep_card : IsIndep5 140 k4blk8 ∧ k4blk8.card = 16008985436180413259740398911460588164980235631880963854132536392683597320068240102055916530546512995940086055408540842133876831712567104083043653317280897107365591675652029489889117317582860332540132048078142914906378101348524322257318252068886232015170201034620205834610979259837724506292141136673192097901034835106905320242655129267777868189654890475776 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl6_indep_card.1 tmpl6_indep_card.1) tmpl1_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl6 tmpl6 tmpl1 tmpl2
  rw [tmpl6_indep_card.2, tmpl1_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk9 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl6 tmpl7) tmpl1) tmpl2
private lemma k4blk9_indep_card : IsIndep5 140 k4blk9 ∧ k4blk9.card = 30475991596673183188677404837889321063652252054826646340363236285459320041641275531065934808008575066290938180859597718011558019793065027200798372004252246870870755663875179901370697873834228855969495426740581787159427152159865552022969338145605972888253803951829666993293653281238708060358639034664202603323834721828409395633126144968420388496775887305344 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl6_indep_card.1 tmpl7_indep_card.1) tmpl1_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl6 tmpl7 tmpl1 tmpl2
  rw [tmpl6_indep_card.2, tmpl7_indep_card.2, tmpl1_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk10 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl6 tmpl3) tmpl2) tmpl2
private lemma k4blk10_indep_card : IsIndep5 140 k4blk10 ∧ k4blk10.card = 36125685765885745165343844864685603350198810082193393216544250979816304795343653727507347948719430805329549034312702743361130117046964691933523053711110807785141506654952441216860295768743517975283901013543994566735479694969350122365614380613144945512827425127049414293482745024822573657492218794425040348390655267789859312306398528839555704643273867953152 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl6_indep_card.1 tmpl3_indep_card.1) tmpl2_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl6 tmpl3 tmpl2 tmpl2
  rw [tmpl6_indep_card.2, tmpl3_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk11 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl6 tmpl2) tmpl6) tmpl2
private lemma k4blk11_indep_card : IsIndep5 140 k4blk11 ∧ k4blk11.card = 16008985436180413259740398911460588164980235631880963854132536392683597320068240102055916530546512995940086055408540842133876831712567104083043653317280897107365591675652029489889117317582860332540132048078142914906378101348524322257318252068886232015170201034620205834610979259837724506292141136673192097901034835106905320242655129267777868189654890475776 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl6_indep_card.1 tmpl2_indep_card.1) tmpl6_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl6 tmpl2 tmpl6 tmpl2
  rw [tmpl6_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk12 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl6 tmpl2) tmpl7) tmpl2
private lemma k4blk12_indep_card : IsIndep5 140 k4blk12 ∧ k4blk12.card = 30475991596673183188677404837889321063652252054826646340363236285459320041641275531065934808008575066290938180859597718011558019793065027200798372004252246870870755663875179901370697873834228855969495426740581787159427152159865552022969338145605972888253803951829666993293653281238708060358639034664202603323834721828409395633126144968420388496775887305344 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl6_indep_card.1 tmpl2_indep_card.1) tmpl7_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl6 tmpl2 tmpl7 tmpl2
  rw [tmpl6_indep_card.2, tmpl2_indep_card.2, tmpl7_indep_card.2] at hc
  exact hc
noncomputable def k4blk13 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl5 tmpl1) tmpl3) tmpl1
private lemma k4blk13_indep_card : IsIndep5 140 k4blk13 ∧ k4blk13.card = 36173852754128344216475172998317441751149761904141597771975170448254302590133236302711301292073174607614092423377066885813902096269056241848218696438717243832880515638036980993233898249712311598464526580302069150920536668633631312609080877242914194730078301038253982438766391811846769077792529823007065635298018344274128186281200896462686947700413635363840 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl5_indep_card.1 tmpl1_indep_card.1) tmpl3_indep_card.1) tmpl1_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl5 tmpl1 tmpl3 tmpl1
  rw [tmpl5_indep_card.2, tmpl1_indep_card.2, tmpl3_indep_card.2] at hc
  exact hc
noncomputable def k4blk14 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl7 tmpl0) tmpl0) tmpl1
private lemma k4blk14_indep_card : IsIndep5 140 k4blk14 ∧ k4blk14.card = 2529127673053892091059026682372906599414390908970597012216443987244944302490019329456494815144962883185354420212617814310458396384273362579776600060419984508559141051541231209384238991068951670632012255411940515046363244511302495737753424563962220806157603925167169553529429512276983925861585797211954956405279966019166416117817095120102345175990824127305064 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl7_indep_card.1 tmpl0_indep_card.1) tmpl0_indep_card.1) tmpl1_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl7 tmpl0 tmpl0 tmpl1
  rw [tmpl7_indep_card.2, tmpl0_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk15 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl7 tmpl5) tmpl2) tmpl2
private lemma k4blk15_indep_card : IsIndep5 140 k4blk15 ∧ k4blk15.card = 30516625752061444596578932802279639882956592125863461909543470532576490891737023826397178821550636720048936087293178348381100710218881365637013365533762368661456538528628877982923741362353116874705743177658628698718706625547101907202350556186088392551478021305010578519726566461016711756135895363084758833286207822985257754968206686156253289642486729124480 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl7_indep_card.1 tmpl5_indep_card.1) tmpl2_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl7 tmpl5 tmpl2 tmpl2
  rw [tmpl7_indep_card.2, tmpl5_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk16 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl7 tmpl4) tmpl1) tmpl2
private lemma k4blk16_indep_card : IsIndep5 140 k4blk16 ∧ k4blk16.card = 57972901545420372558035594600171365642815784688159073899569869996548437582459242116461655729275719303062569193708387353669346346308791773703346551925154642725337551858204881910105138132600622937868997109439175847333343695085472527760393367042756782470508625463354439812464941720232087891453432185971971803505004644205848690438833291309115606428039397012032 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl7_indep_card.1 tmpl4_indep_card.1) tmpl1_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl7 tmpl4 tmpl1 tmpl2
  rw [tmpl7_indep_card.2, tmpl4_indep_card.2, tmpl1_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk17 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl7 tmpl3) tmpl2) tmpl2
private lemma k4blk17_indep_card : IsIndep5 140 k4blk17 ∧ k4blk17.card = 68771759473089363874141189370662434090248994910990028650330718538274869224901967595879829503739472581432601003320635936861950580808913908851447096182355135503684556581528326280889981882078844872864037704085593938009451866382449004734347234171271494413339886638511775144413908225467877495507255371868854776791959907771339053661437756733058699755879608601088 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl7_indep_card.1 tmpl3_indep_card.1) tmpl2_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl7 tmpl3 tmpl2 tmpl2
  rw [tmpl7_indep_card.2, tmpl3_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk18 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl7 tmpl2) tmpl4) tmpl2
private lemma k4blk18_indep_card : IsIndep5 140 k4blk18 ∧ k4blk18.card = 57972901545420372558035594600171365642815784688159073899569869996548437582459242116461655729275719303062569193708387353669346346308791773703346551925154642725337551858204881910105138132600622937868997109439175847333343695085472527760393367042756782470508625463354439812464941720232087891453432185971971803505004644205848690438833291309115606428039397012032 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl7_indep_card.1 tmpl2_indep_card.1) tmpl4_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl7 tmpl2 tmpl4 tmpl2
  rw [tmpl7_indep_card.2, tmpl2_indep_card.2, tmpl4_indep_card.2] at hc
  exact hc
noncomputable def k4blk19 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl7 tmpl1) tmpl5) tmpl2
private lemma k4blk19_indep_card : IsIndep5 140 k4blk19 ∧ k4blk19.card = 30516625752061444596578932802279639882956592125863461909543470532576490891737023826397178821550636720048936087293178348381100710218881365637013365533762368661456538528628877982923741362353116874705743177658628698718706625547101907202350556186088392551478021305010578519726566461016711756135895363084758833286207822985257754968206686156253289642486729124480 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl7_indep_card.1 tmpl1_indep_card.1) tmpl5_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl7 tmpl1 tmpl5 tmpl2
  rw [tmpl7_indep_card.2, tmpl1_indep_card.2, tmpl5_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk20 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl4 tmpl1) tmpl3) tmpl2
private lemma k4blk20_indep_card : IsIndep5 140 k4blk20 ∧ k4blk20.card = 68720022366560417243623727428533248862562364812089674963070446069965776999389716345722170277908291127523564136495954785977349416399145643298537862949202967179110882634310582537597971949369073360883817903239616949485565350678441805051860102168264930130259120215398419210256892761204948898180350399657069359857848437460961717026431974326790330951600278227456 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl4_indep_card.1 tmpl1_indep_card.1) tmpl3_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl4 tmpl1 tmpl3 tmpl2
  rw [tmpl4_indep_card.2, tmpl1_indep_card.2, tmpl3_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk21 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl3 tmpl0) tmpl0) tmpl2
private lemma k4blk21_indep_card : IsIndep5 140 k4blk21 ∧ k4blk21.card = 2997981912704178026745069244972530539860766688019385073099137056742412510972946526470150689350971288947946608084215446193064447696464866208940370830666974400438583548039670140731572014188974115563389902149987520809440576248228534476793933393752682791359060215357383853535394052627754623229701591717516291889604437541948564715943160167483406666255498012302912 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl3_indep_card.1 tmpl0_indep_card.1) tmpl0_indep_card.1) tmpl2_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl3 tmpl0 tmpl0 tmpl2
  rw [tmpl3_indep_card.2, tmpl0_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk22 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl3 tmpl6) tmpl1) tmpl1
private lemma k4blk22_indep_card : IsIndep5 140 k4blk22 ∧ k4blk22.card = 36125685765885745165343844864685603350198810082193393216544250979816304795343653727507347948719430805329549034312702743361130117046964691933523053711110807785141506654952441216860295768743517975283901013543994566735479694969350122365614380613144945512827425127049414293482745024822573657492218794425040348390655267789859312306398528839555704643273867953152 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl3_indep_card.1 tmpl6_indep_card.1) tmpl1_indep_card.1) tmpl1_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl3 tmpl6 tmpl1 tmpl1
  rw [tmpl3_indep_card.2, tmpl6_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk23 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl3 tmpl7) tmpl1) tmpl1
private lemma k4blk23_indep_card : IsIndep5 140 k4blk23 ∧ k4blk23.card = 68771759473089363874141189370662434090248994910990028650330718538274869224901967595879829503739472581432601003320635936861950580808913908851447096182355135503684556581528326280889981882078844872864037704085593938009451866382449004734347234171271494413339886638511775144413908225467877495507255371868854776791959907771339053661437756733058699755879608601088 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl3_indep_card.1 tmpl7_indep_card.1) tmpl1_indep_card.1) tmpl1_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl3 tmpl7 tmpl1 tmpl1
  rw [tmpl3_indep_card.2, tmpl7_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk24 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl3 tmpl3) tmpl2) tmpl1
private lemma k4blk24_indep_card : IsIndep5 140 k4blk24 ∧ k4blk24.card = 81520792011345328231489689682277455060026203112203249443003323649365446930994035866485394259905518258316865392065140183066034377714114862820235117351829916826231399178204053098915908412385023033586124917585055879555085263782423902242669564318644695882045652051542245517094146872017993723010947211531505796548339895030684041223637860405592795899123928469504 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl3_indep_card.1 tmpl3_indep_card.1) tmpl2_indep_card.1) tmpl1_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl3 tmpl3 tmpl2 tmpl1
  rw [tmpl3_indep_card.2, tmpl2_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk25 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl3 tmpl2) tmpl6) tmpl1
private lemma k4blk25_indep_card : IsIndep5 140 k4blk25 ∧ k4blk25.card = 36125685765885745165343844864685603350198810082193393216544250979816304795343653727507347948719430805329549034312702743361130117046964691933523053711110807785141506654952441216860295768743517975283901013543994566735479694969350122365614380613144945512827425127049414293482745024822573657492218794425040348390655267789859312306398528839555704643273867953152 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl3_indep_card.1 tmpl2_indep_card.1) tmpl6_indep_card.1) tmpl1_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl3 tmpl2 tmpl6 tmpl1
  rw [tmpl3_indep_card.2, tmpl2_indep_card.2, tmpl6_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk26 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl3 tmpl2) tmpl7) tmpl1
private lemma k4blk26_indep_card : IsIndep5 140 k4blk26 ∧ k4blk26.card = 68771759473089363874141189370662434090248994910990028650330718538274869224901967595879829503739472581432601003320635936861950580808913908851447096182355135503684556581528326280889981882078844872864037704085593938009451866382449004734347234171271494413339886638511775144413908225467877495507255371868854776791959907771339053661437756733058699755879608601088 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl3_indep_card.1 tmpl2_indep_card.1) tmpl7_indep_card.1) tmpl1_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl3 tmpl2 tmpl7 tmpl1
  rw [tmpl3_indep_card.2, tmpl2_indep_card.2, tmpl7_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk27 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl3 tmpl1) tmpl3) tmpl1
private lemma k4blk27_indep_card : IsIndep5 140 k4blk27 ∧ k4blk27.card = 81520792011345328231489689682277455060026203112203249443003323649365446930994035866485394259905518258316865392065140183066034377714114862820235117351829916826231399178204053098915908412385023033586124917585055879555085263782423902242669564318644695882045652051542245517094146872017993723010947211531505796548339895030684041223637860405592795899123928469504 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl3_indep_card.1 tmpl1_indep_card.1) tmpl3_indep_card.1) tmpl1_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl3 tmpl1 tmpl3 tmpl1
  rw [tmpl3_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk28 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl4) tmpl2) tmpl3
private lemma k4blk28_indep_card : IsIndep5 140 k4blk28 ∧ k4blk28.card = 68720022366560417243623727428533248862562364812089674963070446069965776999389716345722170277908291127523564136495954785977349416399145643298537862949202967179110882634310582537597971949369073360883817903239616949485565350678441805051860102168264930130259120215398419210256892761204948898180350399657069359857848437460961717026431974326790330951600278227456 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl4_indep_card.1) tmpl2_indep_card.1) tmpl3_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl4 tmpl2 tmpl3
  rw [tmpl2_indep_card.2, tmpl4_indep_card.2, tmpl3_indep_card.2] at hc
  exact hc
noncomputable def k4blk29 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl0) tmpl0) tmpl4
private lemma k4blk29_indep_card : IsIndep5 140 k4blk29 ∧ k4blk29.card = 2527225006191089226530722370503178367993658903081344568644226328528426904137583736039934557481790668558439751375976727382475126142586314926430865452655217905178465978802859895823783330260798238720775329924470282570005842028680564331562971249559052048053272632176189183480222633607678729336678437800646456350788396601791638110644224106925076076739129505668968 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl0_indep_card.1) tmpl0_indep_card.1) tmpl4_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl0 tmpl0 tmpl4
  rw [tmpl2_indep_card.2, tmpl0_indep_card.2, tmpl4_indep_card.2] at hc
  exact hc
noncomputable def k4blk30 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl5) tmpl1) tmpl3
private lemma k4blk30_indep_card : IsIndep5 140 k4blk30 ∧ k4blk30.card = 36173852754128344216475172998317441751149761904141597771975170448254302590133236302711301292073174607614092423377066885813902096269056241848218696438717243832880515638036980993233898249712311598464526580302069150920536668633631312609080877242914194730078301038253982438766391811846769077792529823007065635298018344274128186281200896462686947700413635363840 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl5_indep_card.1) tmpl1_indep_card.1) tmpl3_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl5 tmpl1 tmpl3
  rw [tmpl2_indep_card.2, tmpl5_indep_card.2, tmpl1_indep_card.2, tmpl3_indep_card.2] at hc
  exact hc
noncomputable def k4blk31 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl3) tmpl1) tmpl3
private lemma k4blk31_indep_card : IsIndep5 140 k4blk31 ∧ k4blk31.card = 81520792011345328231489689682277455060026203112203249443003323649365446930994035866485394259905518258316865392065140183066034377714114862820235117351829916826231399178204053098915908412385023033586124917585055879555085263782423902242669564318644695882045652051542245517094146872017993723010947211531505796548339895030684041223637860405592795899123928469504 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl3_indep_card.1) tmpl1_indep_card.1) tmpl3_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl3 tmpl1 tmpl3
  rw [tmpl2_indep_card.2, tmpl3_indep_card.2, tmpl1_indep_card.2] at hc
  exact hc
noncomputable def k4blk32 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl7) tmpl1) tmpl5
private lemma k4blk32_indep_card : IsIndep5 140 k4blk32 ∧ k4blk32.card = 30516625752061444596578932802279639882956592125863461909543470532576490891737023826397178821550636720048936087293178348381100710218881365637013365533762368661456538528628877982923741362353116874705743177658628698718706625547101907202350556186088392551478021305010578519726566461016711756135895363084758833286207822985257754968206686156253289642486729124480 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl7_indep_card.1) tmpl1_indep_card.1) tmpl5_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl7 tmpl1 tmpl5
  rw [tmpl2_indep_card.2, tmpl7_indep_card.2, tmpl1_indep_card.2, tmpl5_indep_card.2] at hc
  exact hc
noncomputable def k4blk33 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl3) tmpl2) tmpl5
private lemma k4blk33_indep_card : IsIndep5 140 k4blk33 ∧ k4blk33.card = 36173852754128344216475172998317441751149761904141597771975170448254302590133236302711301292073174607614092423377066885813902096269056241848218696438717243832880515638036980993233898249712311598464526580302069150920536668633631312609080877242914194730078301038253982438766391811846769077792529823007065635298018344274128186281200896462686947700413635363840 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl3_indep_card.1) tmpl2_indep_card.1) tmpl5_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl3 tmpl2 tmpl5
  rw [tmpl2_indep_card.2, tmpl3_indep_card.2, tmpl5_indep_card.2] at hc
  exact hc
noncomputable def k4blk34 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl2) tmpl7) tmpl5
private lemma k4blk34_indep_card : IsIndep5 140 k4blk34 ∧ k4blk34.card = 30516625752061444596578932802279639882956592125863461909543470532576490891737023826397178821550636720048936087293178348381100710218881365637013365533762368661456538528628877982923741362353116874705743177658628698718706625547101907202350556186088392551478021305010578519726566461016711756135895363084758833286207822985257754968206686156253289642486729124480 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl2_indep_card.1) tmpl7_indep_card.1) tmpl5_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl2 tmpl7 tmpl5
  rw [tmpl2_indep_card.2, tmpl7_indep_card.2, tmpl5_indep_card.2] at hc
  exact hc
noncomputable def k4blk35 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl2) tmpl6) tmpl5
private lemma k4blk35_indep_card : IsIndep5 140 k4blk35 ∧ k4blk35.card = 16030330487407333135257987309382154796478727502689075901745070921271847754365927537311419102130291569437858715101503256920156047320534096279467892852826036701995275461958739589142179216813023013042371508094531305302096222223580441173925136264457121317186533775385961170019263100958307124945566132436690395441116344326484747084169373716613503259213231345920 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl2_indep_card.1) tmpl6_indep_card.1) tmpl5_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl2 tmpl6 tmpl5
  rw [tmpl2_indep_card.2, tmpl6_indep_card.2, tmpl5_indep_card.2] at hc
  exact hc
noncomputable def k4blk36 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl2) tmpl5) tmpl3
private lemma k4blk36_indep_card : IsIndep5 140 k4blk36 ∧ k4blk36.card = 36173852754128344216475172998317441751149761904141597771975170448254302590133236302711301292073174607614092423377066885813902096269056241848218696438717243832880515638036980993233898249712311598464526580302069150920536668633631312609080877242914194730078301038253982438766391811846769077792529823007065635298018344274128186281200896462686947700413635363840 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl2_indep_card.1) tmpl5_indep_card.1) tmpl3_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl2 tmpl5 tmpl3
  rw [tmpl2_indep_card.2, tmpl5_indep_card.2, tmpl3_indep_card.2] at hc
  exact hc
noncomputable def k4blk37 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl2) tmpl3) tmpl3
private lemma k4blk37_indep_card : IsIndep5 140 k4blk37 ∧ k4blk37.card = 81520792011345328231489689682277455060026203112203249443003323649365446930994035866485394259905518258316865392065140183066034377714114862820235117351829916826231399178204053098915908412385023033586124917585055879555085263782423902242669564318644695882045652051542245517094146872017993723010947211531505796548339895030684041223637860405592795899123928469504 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl2_indep_card.1) tmpl3_indep_card.1) tmpl3_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl2 tmpl3 tmpl3
  rw [tmpl2_indep_card.2, tmpl3_indep_card.2] at hc
  exact hc
noncomputable def k4blk38 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl1) tmpl3) tmpl5
private lemma k4blk38_indep_card : IsIndep5 140 k4blk38 ∧ k4blk38.card = 36173852754128344216475172998317441751149761904141597771975170448254302590133236302711301292073174607614092423377066885813902096269056241848218696438717243832880515638036980993233898249712311598464526580302069150920536668633631312609080877242914194730078301038253982438766391811846769077792529823007065635298018344274128186281200896462686947700413635363840 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl1_indep_card.1) tmpl3_indep_card.1) tmpl5_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl1 tmpl3 tmpl5
  rw [tmpl2_indep_card.2, tmpl1_indep_card.2, tmpl3_indep_card.2, tmpl5_indep_card.2] at hc
  exact hc
noncomputable def k4blk39 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl2 tmpl1) tmpl4) tmpl3
private lemma k4blk39_indep_card : IsIndep5 140 k4blk39 ∧ k4blk39.card = 68720022366560417243623727428533248862562364812089674963070446069965776999389716345722170277908291127523564136495954785977349416399145643298537862949202967179110882634310582537597971949369073360883817903239616949485565350678441805051860102168264930130259120215398419210256892761204948898180350399657069359857848437460961717026431974326790330951600278227456 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl2_indep_card.1 tmpl1_indep_card.1) tmpl4_indep_card.1) tmpl3_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl2 tmpl1 tmpl4 tmpl3
  rw [tmpl2_indep_card.2, tmpl1_indep_card.2, tmpl4_indep_card.2, tmpl3_indep_card.2] at hc
  exact hc
noncomputable def k4blk40 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl1 tmpl6) tmpl1) tmpl5
private lemma k4blk40_indep_card : IsIndep5 140 k4blk40 ∧ k4blk40.card = 16030330487407333135257987309382154796478727502689075901745070921271847754365927537311419102130291569437858715101503256920156047320534096279467892852826036701995275461958739589142179216813023013042371508094531305302096222223580441173925136264457121317186533775385961170019263100958307124945566132436690395441116344326484747084169373716613503259213231345920 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl1_indep_card.1 tmpl6_indep_card.1) tmpl1_indep_card.1) tmpl5_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl1 tmpl6 tmpl1 tmpl5
  rw [tmpl1_indep_card.2, tmpl6_indep_card.2, tmpl5_indep_card.2] at hc
  exact hc
noncomputable def k4blk41 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl1 tmpl0) tmpl0) tmpl5
private lemma k4blk41_indep_card : IsIndep5 140 k4blk41 ∧ k4blk41.card = 1330317745865473191926936720382391775841792135912858252596800121893933134887615570012972545047281933695358102671650795749703132405844092944322202217045938550028078820775683847799755517794946502952922945230446118819310589818012490372770612422051659252956952118388293902969635434903855387712827030766866374424126525470576537334107597089718540711779961884965520 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl1_indep_card.1 tmpl0_indep_card.1) tmpl0_indep_card.1) tmpl5_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl1 tmpl0 tmpl0 tmpl5
  rw [tmpl1_indep_card.2, tmpl0_indep_card.2, tmpl5_indep_card.2] at hc
  exact hc
noncomputable def k4blk42 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl1 tmpl0) tmpl0) tmpl3
private lemma k4blk42_indep_card : IsIndep5 140 k4blk42 ∧ k4blk42.card = 2997981912704178026745069244972530539860766688019385073099137056742412510972946526470150689350971288947946608084215446193064447696464866208940370830666974400438583548039670140731572014188974115563389902149987520809440576248228534476793933393752682791359060215357383853535394052627754623229701591717516291889604437541948564715943160167483406666255498012302912 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl1_indep_card.1 tmpl0_indep_card.1) tmpl0_indep_card.1) tmpl3_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl1 tmpl0 tmpl0 tmpl3
  rw [tmpl1_indep_card.2, tmpl0_indep_card.2, tmpl3_indep_card.2] at hc
  exact hc
noncomputable def k4blk43 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl1 tmpl3) tmpl1) tmpl4
private lemma k4blk43_indep_card : IsIndep5 140 k4blk43 ∧ k4blk43.card = 68720022366560417243623727428533248862562364812089674963070446069965776999389716345722170277908291127523564136495954785977349416399145643298537862949202967179110882634310582537597971949369073360883817903239616949485565350678441805051860102168264930130259120215398419210256892761204948898180350399657069359857848437460961717026431974326790330951600278227456 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl1_indep_card.1 tmpl3_indep_card.1) tmpl1_indep_card.1) tmpl4_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl1 tmpl3 tmpl1 tmpl4
  rw [tmpl1_indep_card.2, tmpl3_indep_card.2, tmpl4_indep_card.2] at hc
  exact hc
noncomputable def k4blk44 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl1 tmpl5) tmpl1) tmpl4
private lemma k4blk44_indep_card : IsIndep5 140 k4blk44 ∧ k4blk44.card = 30493668044863969075415381444014111480863009886053584645332179372056791740831179950250365301545855262633758096037028744566526294153129970880110839871516882403566338327757875550572422985120401122459991780366847166959260538065810442274863970946145860831733062226518700024404530498509881350092537503589824871098142408859271076616967239782709354141962717317760 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl1_indep_card.1 tmpl5_indep_card.1) tmpl1_indep_card.1) tmpl4_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl1 tmpl5 tmpl1 tmpl4
  rw [tmpl1_indep_card.2, tmpl5_indep_card.2, tmpl4_indep_card.2] at hc
  exact hc
noncomputable def k4blk45 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl1 tmpl4) tmpl2) tmpl4
private lemma k4blk45_indep_card : IsIndep5 140 k4blk45 ∧ k4blk45.card = 57929288437277905953747174499753577039336402000934257149627835459230645131136859485272707998537380374991404039075591581832462181457678699614269506281619794878363507595222617214483952661900464894196100651685025024199459047958811612964106694602098817821046732151590422317092265552643915835584098408630556435752627010700495345706367005937509876125635575185984 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl1_indep_card.1 tmpl4_indep_card.1) tmpl2_indep_card.1) tmpl4_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl1 tmpl4 tmpl2 tmpl4
  rw [tmpl1_indep_card.2, tmpl4_indep_card.2, tmpl2_indep_card.2] at hc
  exact hc
noncomputable def k4blk46 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl1 tmpl1) tmpl7) tmpl4
private lemma k4blk46_indep_card : IsIndep5 140 k4blk46 ∧ k4blk46.card = 57972901545420372558035594600171365642815784688159073899569869996548437582459242116461655729275719303062569193708387353669346346308791773703346551925154642725337551858204881910105138132600622937868997109439175847333343695085472527760393367042756782470508625463354439812464941720232087891453432185971971803505004644205848690438833291309115606428039397012032 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl1_indep_card.1 tmpl1_indep_card.1) tmpl7_indep_card.1) tmpl4_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl1 tmpl1 tmpl7 tmpl4
  rw [tmpl1_indep_card.2, tmpl7_indep_card.2, tmpl4_indep_card.2] at hc
  exact hc
noncomputable def k4blk47 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl1 tmpl2) tmpl3) tmpl4
private lemma k4blk47_indep_card : IsIndep5 140 k4blk47 ∧ k4blk47.card = 68720022366560417243623727428533248862562364812089674963070446069965776999389716345722170277908291127523564136495954785977349416399145643298537862949202967179110882634310582537597971949369073360883817903239616949485565350678441805051860102168264930130259120215398419210256892761204948898180350399657069359857848437460961717026431974326790330951600278227456 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl1_indep_card.1 tmpl2_indep_card.1) tmpl3_indep_card.1) tmpl4_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl1 tmpl2 tmpl3 tmpl4
  rw [tmpl1_indep_card.2, tmpl2_indep_card.2, tmpl3_indep_card.2, tmpl4_indep_card.2] at hc
  exact hc
noncomputable def k4blk48 : Finset (Fin 140 → V5) :=
  prodSet5 (prodSet5 (prodSet5 tmpl1 tmpl1) tmpl6) tmpl4
private lemma k4blk48_indep_card : IsIndep5 140 k4blk48 ∧ k4blk48.card = 30453064458616909571563268107007617828288720443116075095122189288200523042079861843170076482885157981373436587266898118553117091054798032025813766021470143002434362441367316052927850246768380084471099497877590811940372139039823837727033604088123877353516983273153692890206207280191133236690490466795922602679646391085113937641038748952003497715635351411328 := by
  refine ⟨prodSet5_indep (prodSet5_indep (prodSet5_indep tmpl1_indep_card.1 tmpl1_indep_card.1) tmpl6_indep_card.1) tmpl4_indep_card.1, ?_⟩
  have hc := prodSet5_4_card tmpl1 tmpl1 tmpl6 tmpl4
  rw [tmpl1_indep_card.2, tmpl6_indep_card.2, tmpl4_indep_card.2] at hc
  exact hc

def M_exact : ℕ := 139380166325107215658189056591135362217984693628823707898578680241186560341517262055750649480635482596225332806849317972310252046051702423836086065730593937846243070397591202650331878536811703070050704550333100088316751496198226410518521535980495299613512283876073368141016921383927315794473646928861921133138448887221913929478043111277462204762377657090739777

noncomputable def finalSet : Finset (Fin 140 → V5) := ((((((((((((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) ∪ k4blk40) ∪ k4blk41) ∪ k4blk42) ∪ k4blk43) ∪ k4blk44) ∪ k4blk45) ∪ k4blk46) ∪ k4blk47) ∪ k4blk48)

theorem finalSet_indep_and_card : IsIndep5 140 finalSet ∧ finalSet.card = M_exact := by
  have hi0 := k4blk0_indep_card.1; have hc0 := k4blk0_indep_card.2
  have hs1 : Sep5 140 k4blk0 k4blk1 := k4_sep_2 tsep_0_1
  have hi1 := hi0.union k4blk1_indep_card.1 hs1
  have hc1 := (card_union_of_sep5 hs1).trans (by rw [hc0, k4blk1_indep_card.2])
  have hs2 : Sep5 140 (k4blk0 ∪ k4blk1) k4blk2 := (k4_sep_2 tsep_0_2).union_left (k4_sep_1 tsep_4_5.symm)
  have hi2 := hi1.union k4blk2_indep_card.1 hs2
  have hc2 := (card_union_of_sep5 hs2).trans (by rw [hc1, k4blk2_indep_card.2])
  have hs3 : Sep5 140 ((k4blk0 ∪ k4blk1) ∪ k4blk2) k4blk3 := ((k4_sep_2 tsep_0_1).union_left (k4_sep_1 tsep_3_5.symm)).union_left (k4_sep_1 tsep_3_4.symm)
  have hi3 := hi2.union k4blk3_indep_card.1 hs3
  have hc3 := (card_union_of_sep5 hs3).trans (by rw [hc2, k4blk3_indep_card.2])
  have hs4 : Sep5 140 (((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) k4blk4 := (((k4_sep_1 tsep_0_2).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_2 tsep_1_5)
  have hi4 := hi3.union k4blk4_indep_card.1 hs4
  have hc4 := (card_union_of_sep5 hs4).trans (by rw [hc3, k4blk4_indep_card.2])
  have hs5 : Sep5 140 ((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) k4blk5 := ((((k4_sep_1 tsep_0_2).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_2 tsep_3_5.symm)
  have hi5 := hi4.union k4blk5_indep_card.1 hs5
  have hc5 := (card_union_of_sep5 hs5).trans (by rw [hc4, k4blk5_indep_card.2])
  have hs6 : Sep5 140 (((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) k4blk6 := (((((k4_sep_1 tsep_0_1).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_2 tsep_2_4)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_4_5.symm)).union_left (k4_sep_2 tsep_3_4)
  have hi6 := hi5.union k4blk6_indep_card.1 hs6
  have hc6 := (card_union_of_sep5 hs6).trans (by rw [hc5, k4blk6_indep_card.2])
  have hs7 : Sep5 140 ((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) k4blk7 := ((((((k4_sep_3 tsep_0_1).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_1.symm)
  have hi7 := hi6.union k4blk7_indep_card.1 hs7
  have hc7 := (card_union_of_sep5 hs7).trans (by rw [hc6, k4blk7_indep_card.2])
  have hs8 : Sep5 140 (((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) k4blk8 := (((((((k4_sep_2 tsep_0_1).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_1 tsep_3_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_2 tsep_0_1)
  have hi8 := hi7.union k4blk8_indep_card.1 hs8
  have hc8 := (card_union_of_sep5 hs8).trans (by rw [hc7, k4blk8_indep_card.2])
  have hs9 : Sep5 140 ((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) k4blk9 := ((((((((k4_sep_2 tsep_0_1).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_1 tsep_3_7)).union_left (k4_sep_1 tsep_2_7)).union_left (k4_sep_1 tsep_2_7)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_6_7)
  have hi9 := hi8.union k4blk9_indep_card.1 hs9
  have hc9 := (card_union_of_sep5 hs9).trans (by rw [hc8, k4blk9_indep_card.2])
  have hs10 : Sep5 140 (((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) k4blk10 := (((((((((k4_sep_2 tsep_0_2).union_left (k4_sep_1 tsep_3_5.symm)).union_left (k4_sep_1 tsep_3_4.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_2 tsep_2_5.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_1 tsep_3_6.symm)).union_left (k4_sep_1 tsep_3_7.symm)
  have hi10 := hi9.union k4blk10_indep_card.1 hs10
  have hc10 := (card_union_of_sep5 hs10).trans (by rw [hc9, k4blk10_indep_card.2])
  have hs11 : Sep5 140 ((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) k4blk11 := ((((((((((k4_sep_1 tsep_0_2).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_2 tsep_3_6)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_6)
  have hi11 := hi10.union k4blk11_indep_card.1 hs11
  have hc11 := (card_union_of_sep5 hs11).trans (by rw [hc10, k4blk11_indep_card.2])
  have hs12 : Sep5 140 (((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) k4blk12 := (((((((((((k4_sep_1 tsep_0_2).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_2 tsep_3_7)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_7)).union_left (k4_sep_2 tsep_6_7)
  have hi12 := hi11.union k4blk12_indep_card.1 hs12
  have hc12 := (card_union_of_sep5 hs12).trans (by rw [hc11, k4blk12_indep_card.2])
  have hs13 : Sep5 140 ((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) k4blk13 := ((((((((((((k4_sep_1 tsep_0_1).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_3_5.symm)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_2 tsep_3_4.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_3_6.symm)).union_left (k4_sep_2 tsep_3_7.symm)
  have hi13 := hi12.union k4blk13_indep_card.1 hs13
  have hc13 := (card_union_of_sep5 hs13).trans (by rw [hc12, k4blk13_indep_card.2])
  have hs14 : Sep5 140 (((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) k4blk14 := (((((((((((((k4_sep_3 tsep_0_1).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_1 tsep_0_1.symm)
  have hi14 := hi13.union k4blk14_indep_card.1 hs14
  have hc14 := (card_union_of_sep5 hs14).trans (by rw [hc13, k4blk14_indep_card.2])
  have hs15 : Sep5 140 ((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) k4blk15 := ((((((((((((((k4_sep_2 tsep_0_2).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_1 tsep_4_5)).union_left (k4_sep_1 tsep_3_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_1_5)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_1 tsep_1_5)).union_left (k4_sep_2 tsep_0_2)
  have hi15 := hi14.union k4blk15_indep_card.1 hs15
  have hc15 := (card_union_of_sep5 hs15).trans (by rw [hc14, k4blk15_indep_card.2])
  have hs16 : Sep5 140 (((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) k4blk16 := (((((((((((((((k4_sep_2 tsep_0_1).union_left (k4_sep_1 tsep_4_5.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_1 tsep_3_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_2 tsep_1_3.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_4_5.symm)
  have hi16 := hi15.union k4blk16_indep_card.1 hs16
  have hc16 := (card_union_of_sep5 hs16).trans (by rw [hc15, k4blk16_indep_card.2])
  have hs17 : Sep5 140 ((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) k4blk17 := ((((((((((((((((k4_sep_2 tsep_0_2).union_left (k4_sep_1 tsep_3_5.symm)).union_left (k4_sep_1 tsep_3_4.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_2 tsep_2_5.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_1 tsep_3_5.symm)).union_left (k4_sep_1 tsep_3_4.symm)
  have hi17 := hi16.union k4blk17_indep_card.1 hs17
  have hc17 := (card_union_of_sep5 hs17).trans (by rw [hc16, k4blk17_indep_card.2])
  have hs18 : Sep5 140 (((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) k4blk18 := (((((((((((((((((k4_sep_1 tsep_0_2).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_2 tsep_4_5.symm)).union_left (k4_sep_2 tsep_3_4)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_2 tsep_3_4)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_2 tsep_2_4)
  have hi18 := hi17.union k4blk18_indep_card.1 hs18
  have hc18 := (card_union_of_sep5 hs18).trans (by rw [hc17, k4blk18_indep_card.2])
  have hs19 : Sep5 140 ((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) k4blk19 := ((((((((((((((((((k4_sep_1 tsep_0_1).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_2 tsep_2_5)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_2 tsep_3_5)).union_left (k4_sep_2 tsep_4_5)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_0 tsep_6_7)).union_left (k4_sep_2 tsep_3_5)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_2 tsep_1_5)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_4_5)
  have hi19 := hi18.union k4blk19_indep_card.1 hs19
  have hc19 := (card_union_of_sep5 hs19).trans (by rw [hc18, k4blk19_indep_card.2])
  have hs20 : Sep5 140 (((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) k4blk20 := (((((((((((((((((((k4_sep_1 tsep_0_1).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_3_5.symm)).union_left (k4_sep_3 tsep_0_2)).union_left (k4_sep_2 tsep_3_4.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_3_6.symm)).union_left (k4_sep_2 tsep_3_7.symm)).union_left (k4_sep_0 tsep_4_5.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_3_4.symm)).union_left (k4_sep_2 tsep_3_5.symm)
  have hi20 := hi19.union k4blk20_indep_card.1 hs20
  have hc20 := (card_union_of_sep5 hs20).trans (by rw [hc19, k4blk20_indep_card.2])
  have hs21 : Sep5 140 ((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) k4blk21 := ((((((((((((((((((((k4_sep_3 tsep_0_2).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_5.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_4.symm)
  have hi21 := hi20.union k4blk21_indep_card.1 hs21
  have hc21 := (card_union_of_sep5 hs21).trans (by rw [hc20, k4blk21_indep_card.2])
  have hs22 : Sep5 140 (((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) k4blk22 := (((((((((((((((((((((k4_sep_2 tsep_0_1).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_1 tsep_3_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_5.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_4.symm)).union_left (k4_sep_2 tsep_0_1)
  have hi22 := hi21.union k4blk22_indep_card.1 hs22
  have hc22 := (card_union_of_sep5 hs22).trans (by rw [hc21, k4blk22_indep_card.2])
  have hs23 : Sep5 140 ((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) k4blk23 := ((((((((((((((((((((((k4_sep_2 tsep_0_1).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_1 tsep_3_7)).union_left (k4_sep_1 tsep_2_7)).union_left (k4_sep_1 tsep_2_7)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_5.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_4.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_6_7)
  have hi23 := hi22.union k4blk23_indep_card.1 hs23
  have hc23 := (card_union_of_sep5 hs23).trans (by rw [hc22, k4blk23_indep_card.2])
  have hs24 : Sep5 140 (((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) k4blk24 := (((((((((((((((((((((((k4_sep_2 tsep_0_2).union_left (k4_sep_1 tsep_3_5.symm)).union_left (k4_sep_1 tsep_3_4.symm)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_2 tsep_2_5.symm)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_5.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_4.symm)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_1 tsep_3_6.symm)).union_left (k4_sep_1 tsep_3_7.symm)
  have hi24 := hi23.union k4blk24_indep_card.1 hs24
  have hc24 := (card_union_of_sep5 hs24).trans (by rw [hc23, k4blk24_indep_card.2])
  have hs25 : Sep5 140 ((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) k4blk25 := ((((((((((((((((((((((((k4_sep_1 tsep_0_2).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_2 tsep_3_6)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_5.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_6)
  have hi25 := hi24.union k4blk25_indep_card.1 hs25
  have hc25 := (card_union_of_sep5 hs25).trans (by rw [hc24, k4blk25_indep_card.2])
  have hs26 : Sep5 140 (((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) k4blk26 := (((((((((((((((((((((((((k4_sep_1 tsep_0_2).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_2 tsep_3_7)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_5.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_7)).union_left (k4_sep_2 tsep_6_7)
  have hi26 := hi25.union k4blk26_indep_card.1 hs26
  have hc26 := (card_union_of_sep5 hs26).trans (by rw [hc25, k4blk26_indep_card.2])
  have hs27 : Sep5 140 ((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) k4blk27 := ((((((((((((((((((((((((((k4_sep_1 tsep_0_1).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_3_5.symm)).union_left (k4_sep_3 tsep_0_1)).union_left (k4_sep_2 tsep_3_4.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_6.symm)).union_left (k4_sep_0 tsep_3_5.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_7.symm)).union_left (k4_sep_0 tsep_3_4.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_3_6.symm)).union_left (k4_sep_2 tsep_3_7.symm)
  have hi27 := hi26.union k4blk27_indep_card.1 hs27
  have hc27 := (card_union_of_sep5 hs27).trans (by rw [hc26, k4blk27_indep_card.2])
  have hs28 : Sep5 140 (((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) k4blk28 := (((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_1 tsep_3_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_3 tsep_1_3)
  have hi28 := hi27.union k4blk28_indep_card.1 hs28
  have hc28 := (card_union_of_sep5 hs28).trans (by rw [hc27, k4blk28_indep_card.2])
  have hs29 : Sep5 140 ((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) k4blk29 := ((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)
  have hi29 := hi28.union k4blk29_indep_card.1 hs29
  have hc29 := (card_union_of_sep5 hs29).trans (by rw [hc28, k4blk29_indep_card.2])
  have hs30 : Sep5 140 (((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) k4blk30 := (((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_1 tsep_3_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_1_5)).union_left (k4_sep_1 tsep_4_5)).union_left (k4_sep_2 tsep_0_1)
  have hi30 := hi29.union k4blk30_indep_card.1 hs30
  have hc30 := (card_union_of_sep5 hs30).trans (by rw [hc29, k4blk30_indep_card.2])
  have hs31 : Sep5 140 ((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) k4blk31 := ((((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_3_6.symm)).union_left (k4_sep_1 tsep_3_7.symm)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_1 tsep_3_4.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_3_5.symm)
  have hi31 := hi30.union k4blk31_indep_card.1 hs31
  have hc31 := (card_union_of_sep5 hs31).trans (by rw [hc30, k4blk31_indep_card.2])
  have hs32 : Sep5 140 (((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) k4blk32 := (((((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_6_7)).union_left (k4_sep_3 tsep_1_5)).union_left (k4_sep_1 tsep_3_7)).union_left (k4_sep_1 tsep_2_7)).union_left (k4_sep_1 tsep_2_7)).union_left (k4_sep_2 tsep_1_3.symm)).union_left (k4_sep_3 tsep_3_5)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_3 tsep_3_5)).union_left (k4_sep_1 tsep_3_7)
  have hi32 := hi31.union k4blk32_indep_card.1 hs32
  have hc32 := (card_union_of_sep5 hs32).trans (by rw [hc31, k4blk32_indep_card.2])
  have hs33 : Sep5 140 ((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) k4blk33 := ((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_1 tsep_3_6.symm)).union_left (k4_sep_1 tsep_3_7.symm)).union_left (k4_sep_3 tsep_1_5)).union_left (k4_sep_2 tsep_2_6.symm)).union_left (k4_sep_2 tsep_2_7.symm)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_1 tsep_3_4.symm)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_1 tsep_3_5.symm)).union_left (k4_sep_3 tsep_3_5)).union_left (k4_sep_1 tsep_3_7.symm)
  have hi33 := hi32.union k4blk33_indep_card.1 hs33
  have hc33 := (card_union_of_sep5 hs33).trans (by rw [hc32, k4blk33_indep_card.2])
  have hs34 : Sep5 140 (((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) k4blk34 := (((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_7)).union_left (k4_sep_2 tsep_6_7)).union_left (k4_sep_3 tsep_1_5)).union_left (k4_sep_2 tsep_3_7)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_3 tsep_3_5)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_7)
  have hi34 := hi33.union k4blk34_indep_card.1 hs34
  have hc34 := (card_union_of_sep5 hs34).trans (by rw [hc33, k4blk34_indep_card.2])
  have hs35 : Sep5 140 ((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) k4blk35 := ((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_6)).union_left (k4_sep_3 tsep_1_5)).union_left (k4_sep_2 tsep_6_7.symm)).union_left (k4_sep_2 tsep_3_6)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_3 tsep_3_5)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_6)).union_left (k4_sep_2 tsep_6_7.symm)
  have hi35 := hi34.union k4blk35_indep_card.1 hs35
  have hc35 := (card_union_of_sep5 hs35).trans (by rw [hc34, k4blk35_indep_card.2])
  have hs36 : Sep5 140 (((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) k4blk36 := (((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_5)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_2 tsep_3_5)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_2 tsep_1_5)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_2 tsep_2_5)).union_left (k4_sep_3 tsep_3_5.symm)).union_left (k4_sep_3 tsep_3_5.symm)
  have hi36 := hi35.union k4blk36_indep_card.1 hs36
  have hc36 := (card_union_of_sep5 hs36).trans (by rw [hc35, k4blk36_indep_card.2])
  have hs37 : Sep5 140 ((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) k4blk37 := ((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_2 tsep_3_6.symm)).union_left (k4_sep_2 tsep_3_7.symm)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_3 tsep_3_5.symm)).union_left (k4_sep_2 tsep_3_7.symm)).union_left (k4_sep_2 tsep_3_6.symm)).union_left (k4_sep_2 tsep_3_5.symm)
  have hi37 := hi36.union k4blk37_indep_card.1 hs37
  have hc37 := (card_union_of_sep5 hs37).trans (by rw [hc36, k4blk37_indep_card.2])
  have hs38 : Sep5 140 (((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) k4blk38 := (((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_3_6.symm)).union_left (k4_sep_2 tsep_3_7.symm)).union_left (k4_sep_3 tsep_1_5)).union_left (k4_sep_3 tsep_3_5)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_3_7.symm)).union_left (k4_sep_2 tsep_3_6.symm)).union_left (k4_sep_2 tsep_3_5.symm)).union_left (k4_sep_3 tsep_3_5)
  have hi38 := hi37.union k4blk38_indep_card.1 hs38
  have hc38 := (card_union_of_sep5 hs38).trans (by rw [hc37, k4blk38_indep_card.2])
  have hs39 : Sep5 140 ((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) k4blk39 := ((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_2).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_0_2)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_6.symm)).union_left (k4_sep_0 tsep_2_5.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_7.symm)).union_left (k4_sep_0 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_2 tsep_3_4)).union_left (k4_sep_2 tsep_2_4)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_3_5.symm)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_3_5.symm)).union_left (k4_sep_3 tsep_3_5.symm)).union_left (k4_sep_2 tsep_4_5.symm)).union_left (k4_sep_2 tsep_3_4)).union_left (k4_sep_2 tsep_3_4)
  have hi39 := hi38.union k4blk39_indep_card.1 hs39
  have hc39 := (card_union_of_sep5 hs39).trans (by rw [hc38, k4blk39_indep_card.2])
  have hs40 : Sep5 140 (((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) k4blk40 := (((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_1).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_3 tsep_2_5)).union_left (k4_sep_1 tsep_6_7.symm)).union_left (k4_sep_1 tsep_3_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_0 tsep_1_5.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_3 tsep_2_5)).union_left (k4_sep_3 tsep_2_5)).union_left (k4_sep_1 tsep_3_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_2 tsep_1_5.symm)).union_left (k4_sep_2 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_3 tsep_3_5)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_3 tsep_3_5)).union_left (k4_sep_1 tsep_3_6)).union_left (k4_sep_1 tsep_6_7.symm)).union_left (k4_sep_1 tsep_3_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_1 tsep_2_6)).union_left (k4_sep_2 tsep_1_3.symm)).union_left (k4_sep_3 tsep_3_5)
  have hi40 := hi39.union k4blk40_indep_card.1 hs40
  have hc40 := (card_union_of_sep5 hs40).trans (by rw [hc39, k4blk40_indep_card.2])
  have hs41 : Sep5 140 ((((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) ∪ k4blk40) k4blk41 := ((((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_1).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_3 tsep_1_5)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_0 tsep_1_5.symm)).union_left (k4_sep_3 tsep_1_5)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_3 tsep_4_5)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_1.symm)
  have hi41 := hi40.union k4blk41_indep_card.1 hs41
  have hc41 := (card_union_of_sep5 hs41).trans (by rw [hc40, k4blk41_indep_card.2])
  have hs42 : Sep5 140 (((((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) ∪ k4blk40) ∪ k4blk41) k4blk42 := (((((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_1).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_0 tsep_1_5.symm)).union_left (k4_sep_3 tsep_1_3)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_3 tsep_3_4.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_2.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_1 tsep_0_1.symm)).union_left (k4_sep_2 tsep_0_1.symm)).union_left (k4_sep_3 tsep_3_5.symm)
  have hi42 := hi41.union k4blk42_indep_card.1 hs42
  have hc42 := (card_union_of_sep5 hs42).trans (by rw [hc41, k4blk42_indep_card.2])
  have hs43 : Sep5 140 ((((((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) ∪ k4blk40) ∪ k4blk41) ∪ k4blk42) k4blk43 := ((((((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_1).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_3_6.symm)).union_left (k4_sep_1 tsep_3_7.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_0 tsep_1_5.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_3_5.symm)).union_left (k4_sep_1 tsep_3_4.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_1 tsep_3_4.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_3_5.symm)).union_left (k4_sep_3 tsep_3_4)).union_left (k4_sep_1 tsep_3_7.symm)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_2 tsep_1_5.symm)).union_left (k4_sep_2 tsep_1_3.symm)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_1 tsep_1_3)).union_left (k4_sep_1 tsep_3_6.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_2 tsep_0_1)
  have hi43 := hi42.union k4blk43_indep_card.1 hs43
  have hc43 := (card_union_of_sep5 hs43).trans (by rw [hc42, k4blk43_indep_card.2])
  have hs44 : Sep5 140 (((((((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) ∪ k4blk40) ∪ k4blk41) ∪ k4blk42) ∪ k4blk43) k4blk44 := (((((((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_1).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_1 tsep_3_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_0 tsep_1_5.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_1 tsep_4_5)).union_left (k4_sep_1 tsep_3_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_1_5)).union_left (k4_sep_1 tsep_1_5)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_1 tsep_4_5)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_3 tsep_3_4)).union_left (k4_sep_1 tsep_3_5)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_1 tsep_3_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_2_5)).union_left (k4_sep_1 tsep_1_5)).union_left (k4_sep_1 tsep_1_5)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_2 tsep_0_1)).union_left (k4_sep_1 tsep_3_5)
  have hi44 := hi43.union k4blk44_indep_card.1 hs44
  have hc44 := (card_union_of_sep5 hs44).trans (by rw [hc43, k4blk44_indep_card.2])
  have hs45 : Sep5 140 ((((((((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) ∪ k4blk40) ∪ k4blk41) ∪ k4blk42) ∪ k4blk43) ∪ k4blk44) k4blk45 := ((((((((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_1).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_1 tsep_3_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_0 tsep_1_5.symm)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_1 tsep_4_5.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_1 tsep_3_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_2 tsep_2_5.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_3 tsep_3_4)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_1 tsep_4_5.symm)).union_left (k4_sep_1 tsep_3_4)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_1 tsep_3_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_1 tsep_2_4)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_2 tsep_2_4.symm)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_2 tsep_0_2)).union_left (k4_sep_1 tsep_3_4)).union_left (k4_sep_1 tsep_4_5.symm)
  have hi45 := hi44.union k4blk45_indep_card.1 hs45
  have hc45 := (card_union_of_sep5 hs45).trans (by rw [hc44, k4blk45_indep_card.2])
  have hs46 : Sep5 140 (((((((((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) ∪ k4blk40) ∪ k4blk41) ∪ k4blk42) ∪ k4blk43) ∪ k4blk44) ∪ k4blk45) k4blk46 := (((((((((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_1).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_6_7)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_0 tsep_1_5.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_2 tsep_3_7)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_2 tsep_2_7)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_2 tsep_6_7)).union_left (k4_sep_3 tsep_3_4)).union_left (k4_sep_2 tsep_3_7)).union_left (k4_sep_2 tsep_3_7)).union_left (k4_sep_3 tsep_3_4)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_2 tsep_2_7)
  have hi46 := hi45.union k4blk46_indep_card.1 hs46
  have hc46 := (card_union_of_sep5 hs46).trans (by rw [hc45, k4blk46_indep_card.2])
  have hs47 : Sep5 140 ((((((((((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) ∪ k4blk40) ∪ k4blk41) ∪ k4blk42) ∪ k4blk43) ∪ k4blk44) ∪ k4blk45) ∪ k4blk46) k4blk47 := ((((((((((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_1).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_2 tsep_3_6.symm)).union_left (k4_sep_2 tsep_3_7.symm)).union_left (k4_sep_0 tsep_1_5.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_2 tsep_3_4.symm)).union_left (k4_sep_2 tsep_3_5.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_1 tsep_2_7.symm)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_2 tsep_3_7.symm)).union_left (k4_sep_2 tsep_3_6.symm)).union_left (k4_sep_2 tsep_3_5.symm)).union_left (k4_sep_3 tsep_3_4)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_2 tsep_3_4.symm)).union_left (k4_sep_1 tsep_2_6.symm)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_1 tsep_0_2)).union_left (k4_sep_2 tsep_1_3)).union_left (k4_sep_1 tsep_2_5.symm)).union_left (k4_sep_1 tsep_2_4.symm)).union_left (k4_sep_2 tsep_3_7.symm)
  have hi47 := hi46.union k4blk47_indep_card.1 hs47
  have hc47 := (card_union_of_sep5 hs47).trans (by rw [hc46, k4blk47_indep_card.2])
  have hs48 : Sep5 140 (((((((((((((((((((((((((((((((((((((((((((((((k4blk0 ∪ k4blk1) ∪ k4blk2) ∪ k4blk3) ∪ k4blk4) ∪ k4blk5) ∪ k4blk6) ∪ k4blk7) ∪ k4blk8) ∪ k4blk9) ∪ k4blk10) ∪ k4blk11) ∪ k4blk12) ∪ k4blk13) ∪ k4blk14) ∪ k4blk15) ∪ k4blk16) ∪ k4blk17) ∪ k4blk18) ∪ k4blk19) ∪ k4blk20) ∪ k4blk21) ∪ k4blk22) ∪ k4blk23) ∪ k4blk24) ∪ k4blk25) ∪ k4blk26) ∪ k4blk27) ∪ k4blk28) ∪ k4blk29) ∪ k4blk30) ∪ k4blk31) ∪ k4blk32) ∪ k4blk33) ∪ k4blk34) ∪ k4blk35) ∪ k4blk36) ∪ k4blk37) ∪ k4blk38) ∪ k4blk39) ∪ k4blk40) ∪ k4blk41) ∪ k4blk42) ∪ k4blk43) ∪ k4blk44) ∪ k4blk45) ∪ k4blk46) ∪ k4blk47) k4blk48 := (((((((((((((((((((((((((((((((((((((((((((((((k4_sep_0 tsep_0_1).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_0 tsep_0_1)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_2 tsep_6_7.symm)).union_left (k4_sep_0 tsep_1_5.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_3 tsep_2_4)).union_left (k4_sep_2 tsep_3_6)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_0 tsep_1_3.symm)).union_left (k4_sep_2 tsep_2_6)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_2 tsep_6_7.symm)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_3 tsep_3_4)).union_left (k4_sep_2 tsep_3_6)).union_left (k4_sep_2 tsep_3_6)).union_left (k4_sep_3 tsep_3_4)).union_left (k4_sep_3 tsep_4_5.symm)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_0_1)).union_left (k4_sep_1 tsep_1_3.symm)).union_left (k4_sep_1 tsep_1_5.symm)).union_left (k4_sep_2 tsep_2_6)).union_left (k4_sep_2 tsep_6_7.symm)).union_left (k4_sep_2 tsep_3_6)
  have hi48 := hi47.union k4blk48_indep_card.1 hs48
  have hc48 := (card_union_of_sep5 hs48).trans (by rw [hc47, k4blk48_indep_card.2])
  exact ⟨hi48, hc48⟩

end ShannonC7C9aLB
