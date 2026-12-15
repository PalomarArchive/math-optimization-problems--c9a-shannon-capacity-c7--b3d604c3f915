# A Shannon Capacity Lower Bound for $C_7$ from a 700-Dimensional Independent Set

We construct an explicit independent set $S \subseteq V(C_7^{\boxtimes 700})$ of exact 360-digit cardinality $M$ in Lean 4, giving the lower bound

$$C_9 = \Theta(C_7) \ge \alpha(C_7^{\boxtimes 700})^{1/700} > 3.2588407947990178053791872645941782299736$$

for the Shannon capacity of the 7-cycle ([`teorth/optimizationproblems` entry `9a`](https://teorth.github.io/optimizationproblems/constants/9a.html)).

## Prior Bounds and Provenance

The Shannon capacity $C_9 = \Theta(C_7) = \sup_{n \ge 1} \alpha(C_7^{\boxtimes n})^{1/n}$ is bounded above by the Lovász theta number $\vartheta(C_7) \approx 3.3177$. Key lower bounds tracked on [`constants/9a.md`](https://teorth.github.io/optimizationproblems/constants/9a.html) (snapshot as of 2026-12-15; an asterisk `*` indicates limited independent verification under the conventions of `optimizationproblems`, and this formalization is likewise unreviewed):

- **S. Polak and A. Schrijver (2019)** (`[PS2018]`, preprint 2018, [arXiv:1808.07438](https://arxiv.org/abs/1808.07438)): $367^{1/5} \approx 3.2579$ in $C_7^{\boxtimes 5}$.
- **Y. Gao (2026)** (`[Gao2026]`, [arXiv:2607.27869](https://arxiv.org/abs/2607.27869)): $3.258789153908\ldots$ in $C_7^{\boxtimes 200}$.
- **P. Buys, S. Polak, and J. Zuiddam (2026)** (`[BPZ2026]`, [arXiv:2607.29681](https://arxiv.org/abs/2607.29681); Lean repo [`spectra-research/shannon-capacity-lean`](https://github.com/spectra-research/shannon-capacity-lean/tree/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65), Apache-2.0): $3.258805369885\ldots$ in $C_7^{\boxtimes 200}$ via Lean-verified 5D base sets and `S2a`/`S3b`/`K4a` substitution rules.
- **R. Tandon (2026)** (`[Tan2026]`, [arXiv:2608.30273](https://arxiv.org/abs/2608.30273)): $3.25883262\ldots$ in $C_7^{\boxtimes 500}$.
- **E. Inan (2026)** (`[Ina2026]`, [doi:10.5281/zenodo.24517880](https://doi.org/10.5281/zenodo.24517880), [`emirhaninan/shannon-capacity-c7`](https://github.com/emirhaninan/shannon-capacity-c7), CC BY 4.0): $3.2588405876\ldots^*$, introducing 700-dimensional flat label side codes of lengths $k = 3, \dots, 9$ and the 272-pair 10-dimensional exchange data (`c7/exchanges.txt`).
- **700D refinements on `constants/9a.md`**: `[C7Edit2026]` and `[LVfa2026]` (`LVfa/c7-shannon-capacity`, $> 3.2588407400\ldots^*$, introducing the 322-point factor `Z`), `[SparksC7X0022026]` (Z. Sparks, $> 3.258840746644\ldots^*$), and `[KawaneC72026]` (R. R. Kawane, [doi:10.5281/zenodo.25129482](https://doi.org/10.5281/zenodo.25129482), $> 3.258840747759\ldots^*$), along with intermediate entries recorded on `constants/9a.md`.

We adapt the Apache-2.0 5-dimensional base independent sets and `S2a`/`S3b`/`K4a` outer substitution structure of `[BPZ2026]` together with the 272-pair 10-dimensional exchange set (`c7/exchanges.txt`, CC BY 4.0) and flat side-code architecture of `[Ina2026]`. We use the 322-point factor $Z = (N \setminus \{4092, 15643\}) \cup \{6494, 15685\}$ previously appearing in `[C7Edit2026]` and `[LVfa2026]` (which shares cardinality 322 with $N$ but has parity profile $(322, 322, 208, 204)$ instead of $(322, 322, 206, 206)$). Our construction employs $Z$ across side codes of lengths $k = 3, \dots, 9$, re-selects the concrete side-code word lists, template realizations, and 106-node construction DAG over the BPZ `S3b`/`K4a` structure, and improves `[KawaneC72026]` by $\approx 4.70 \times 10^{-8}$.

## Theorem Statement (`Challenge.lean`)

`Challenge.lean` defines reflexive adjacency `adjC7` on `Fin 7`, strong-product adjacency `StrongAdj` on `Fin n → Fin 7`, independent sets `IsIndepSet`, and `TargetStatement`:

```lean
def TargetStatement : Prop :=
  ∃ S : Finset (Fin 700 → Fin 7),
    IsIndepSet 700 S ∧
    (32588407947990178053791872645941782299736 : ℕ) ^ 700 <
      S.card * (10 : ℕ) ^ (40 * 700)
```

`Solution.lean` proves `theorem solution : ShannonC7C9aLB.TargetStatement` without importing `Challenge.lean`.

## Proof Architecture

The package contains 17 `.lean` files (14 `C9a.*` proof modules plus `Challenge.lean`, `Solution.lean`, and `AxiomAudit.lean`):

- `Challenge.lean` / `C9a/Defs.lean`: definitions shared by the challenge and solution (`C9a/Defs.lean` mirrors `Challenge.lean` so `Solution.lean` does not import `Challenge.lean`).
- `C9a/Grid5D.lean`, `C9a/Seed5D.lean`: 5D coordinate decoding and the 8 base regions indexed by `Fin 8` (`0=B (359)`, `1=N (322)`, `2=A (19)`, `3=D (26)`, `4=O (8)`, `5=H (8)`, `6=V (8)`, `7=Z (322)`) with 14 proved pairwise separation relations (`B, N, A, D, O, H, V` adapted from BPZ `BaseC7Data.lean`; `Z` from `[C7Edit2026]`/`[LVfa2026]`).
- `C9a/Exchange10DData.lean`, `C9a/Exchange10D.lean`: 10-dimensional `S2a` substitution (BPZ) combined with Inan's 272 dropped and 272 added ordered pairs (`c7/exchanges.txt`, CC BY 4.0), producing an independent set of size 134,753 with safe subset size 27,512.
- `C9a/Trie.lean`, `C9a/Framework.lean`: trie-indexed flat-code independence checker and algebraic independence-preservation framework for block substitutions and strong products.
- `C9a/SideCodes3to7.lean`, `C9a/SideCode8.lean`, `C9a/SideCode9A.lean`, `C9a/SideCode9B.lean`, `C9a/SideCode9.lean`: seven flat side codes of lengths $k = 3, \dots, 9$ over $\{B, N, A, D, O, H, V, Z\}$ (note: lengths $k = 3, 4, 5$ do not use letter `O`):

  - $k=3$: 21 words (6 occurrences of `Z`), independent set `49496015`, safe subset `12846415`
  - $k=4$: 59 words (19 `Z`), independent set `18185380033`, safe subset `5420628656`
  - $k=5$: 169 words (54 `Z`), independent set `6682859200815`, safe subset `2170192342463`
  - $k=6$: 495 words (193 `Z`), independent set `2456189457170401`, safe subset `842148517734640`
  - $k=7$: 1,382 words (900 `Z`), independent set `902811971697887247`, safe subset `320083918319217511`
  - $k=8$: 4,120 words (3,657 `Z`), independent set `331856294515442354497`, safe subset `119960540926154224968`
  - $k=9$: 14,211 words (21,249 `Z`), independent set `121990665472888522579951`, safe subset `44485147212559574175271`

- `C9a/BlockDAG.lean`: 106-node construction DAG building 40-, 80-, and 55-dimensional factors, 47 three-factor products forming 8 templates of dimension 175 (following BPZ `S3b` label triples: `tmpl0..7` correspond to classes `B, V, H, D, A, N, N, A`), and 49 four-template products (`prodSet5 ×4`, following BPZ `K4a`) assembling `finalSet` in dimension $4(8+16+11) \times 5 = 700$ of exact 360-digit cardinality `M_exact`.
- `C9a/PowerBound.lean`: proves `32588407947990178053791872645941782299736 ^ 700 < M_exact * 10 ^ (40 * 700)` via 14 multiplication steps with upward rounding (`power_bound_700`).
- `Solution.lean` / `AxiomAudit.lean`: top-level proof `solution` and `#print axioms solution`.

Finite checks (5D/10D base sets, tries, side codes, and the 14-step power bound) use `decide` (no `native_decide`). Outer DAG cardinality (`finalSet_indep_and_card`) is proved structurally using `prodSet5_4_card`, pairwise coordinate separation (`Sep5`), and `card_union_of_sep5`.

## Scope, Verification, and Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0.

- The only `sorry` occurs in the Comparator placeholder in `Challenge.lean`, which is outside `Solution.lean`'s import closure. `Solution.lean` and its 14 `C9a.*` modules contain no `sorry` or `native_decide`, and `solution` depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- Lean proves the finite 700-dimensional witness inequality; the capacity bound $\Theta(C_7) \ge |S|^{1/700}$ follows from the supremum definition of Shannon capacity (not separately formalized in Lean).
- The combinatorial search for the side-code lists and 106-node DAG schedule was performed outside Lean (search scripts are not included).
- The exact capacity $\Theta(C_7)$ remains open.
- `SHA256SUMS.txt` covers the 25 files in `lower-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

Running `lake build` builds `Challenge` and `Solution` (one expected `sorry` warning from `Challenge.lean`); `AxiomAudit` is built explicitly via `lake build AxiomAudit`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

Original Lean code in this subpackage and components adapted from `spectra-research/shannon-capacity-lean` are licensed under **Apache-2.0** (see [LICENSE](../LICENSE) and [NOTICE](NOTICE)). The 10-dimensional exchange pairs in `C9a/Exchange10DData.lean` are adapted from Emirhan Inan (`c7/exchanges.txt`) under **CC BY 4.0** (see [NOTICE](NOTICE)).
