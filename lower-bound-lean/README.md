# Unconditional 700-Dimensional Lower Bound on the Shannon Capacity of $C_7$ ($C_{9a}$)

This self-contained, unconditional Lean 4.36.0 (`Mathlib v4.36.0`) formalization constructs an explicit independent set $S \subseteq V(C_7^{\boxtimes 700})$ of exact 360-digit cardinality $M$ certifying

$$\Theta(C_7) \ge \alpha(C_7^{\boxtimes 700})^{1/700} > 3.2588407947990178053791872645941782299736$$

for constant `9a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/9a.html), using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Comparison with Prior Literature

The Shannon capacity $\Theta(C_7) = \sup_{n \ge 1} \alpha(C_7^{\boxtimes n})^{1/n}$ is bounded above by the Lovász theta number $\vartheta(C_7) \approx 3.3177$ (`[L1979]`). Key lower bounds tracked on `constants/9a.md` include:

- **Polak and Schrijver (2019)** (`[PS2018]`, [arXiv:1808.07438](https://arxiv.org/abs/1808.07438)): $367^{1/5} \approx 3.2579$ in $C_7^{\boxtimes 5}$.
- **Gao (2026)** (`[Gao2026]`, [arXiv:2607.27869](https://arxiv.org/abs/2607.27869)): $3.258789153908\ldots$ in $C_7^{\boxtimes 200}$.
- **Buys, Polak, and Zuiddam (2026)** (`[BPZ2026]`, [arXiv:2607.29681](https://arxiv.org/abs/2607.29681), [`spectra-research/shannon-capacity-lean`](https://github.com/spectra-research/shannon-capacity-lean/tree/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65), Apache-2.0): $3.258805369885\ldots$ in $C_7^{\boxtimes 200}$ via Lean-verified 5D base independent sets and `S2a`/`K4a` substitution rules.
- **Tandon (2026)** (`[Tan2026]`, [arXiv:2608.30273](https://arxiv.org/abs/2608.30273)): $3.25883262\ldots$ in $C_7^{\boxtimes 500}$.
- **Recent 700-dimensional flat side-code constructions** on `constants/9a.md` (an asterisk `*` marks an unrefereed candidate entry on `teorth/optimizationproblems`): **Inan (2026)** (`[Ina2026]`, [doi:10.5281/zenodo.24517880](https://doi.org/10.5281/zenodo.24517880), $3.2588405876\ldots^*$, introducing flat label side codes of lengths $k = 3, \dots, 9$ in dimension 700), `[LVfa2026]` ($> 3.2588407400\ldots^*$), `[SparksC72026]` ($> 3.258840743626\ldots^*$), `[LaV2026]` ($> 3.258840745092\ldots^*$), `[Feng2026e]` ($> 3.258840745097\ldots^*$), `[SparksC7X0022026]` ($> 3.258840746644\ldots^*$), and **Kawane (2026)** (`[KawaneC72026]`, [doi:10.5281/zenodo.25129482](https://doi.org/10.5281/zenodo.25129482), $> 3.258840747759\ldots^*$).

Adapting the Apache-2.0 5-dimensional base independent sets and `S2a`/`K4a` substitution framework of `[BPZ2026]` together with the 700-dimensional flat side-code architecture of `[Ina2026]`, this formalization extends the side-code alphabet with an eighth 5D region symbol `Z` (distinct parity profile from `N`), newly constructs and optimizes all seven flat side codes of lengths $k = 3, \dots, 9$ over `{B, N, A, D, O, H, V, Z}`, and replaces the outer schedule with a newly optimized 106-node 4-block factored DAG, proving $\alpha(C_7^{\boxtimes 700})^{1/700} > 3.2588407947990178053791872645941782299736$ (improving `[KawaneC72026]` by $\approx 4.7 \times 10^{-8}$).

## Theorem Statement (`Challenge.lean`)

`Challenge.lean` defines reflexive adjacency `adjC7` on `Fin 7`, strong-product adjacency `StrongAdj` on `Fin n → Fin 7`, independent sets `IsIndepSet`, and `TargetStatement`:

```lean
def TargetStatement : Prop :=
  ∃ S : Finset (Fin 700 → Fin 7),
    IsIndepSet 700 S ∧
    (32588407947990178053791872645941782299736 : ℕ) ^ 700 <
      S.card * (10 : ℕ) ^ (40 * 700)
```

`Solution.lean` proves `theorem solution : ShannonC7C9aLB.TargetStatement` unconditionally without importing `Challenge.lean`, with zero external literature assumptions, zero `sorry`, and zero `native_decide`.

## Proof Architecture

The formalization comprises 17 `.lean` files (14 `C9a.*` modules plus `Challenge.lean`, `Solution.lean`, and `AxiomAudit.lean`):

- `Challenge.lean` / `C9a/Defs.lean`: Canonical definitions of `adjC7`, `StrongAdj`, `IsIndepSet`, and `TargetStatement` (`C9a/Defs.lean` mirrors `Challenge.lean` so `Solution.lean` never imports `Challenge.lean`).
- `C9a/Grid5D.lean`, `C9a/Seed5D.lean`, `C9a/Exchange10DData.lean`, `C9a/Exchange10D.lean`: 5-dimensional base independent sets (`I0`, `X`, `PH`, `PV`, private pairs) and 10-dimensional `S2a` exchange rules adapted from the Apache-2.0 base construction of Buys, Polak, and Zuiddam (2026).
- `C9a/Trie.lean`, `C9a/Framework.lean`: Trie-indexed flat-code independence checker and algebraic independence-preservation framework for block substitutions and strong products.
- `C9a/SideCodes3to7.lean`, `C9a/SideCode8.lean`, `C9a/SideCode9A.lean`, `C9a/SideCode9B.lean`, `C9a/SideCode9.lean`: Verified flat side codes of lengths $k = 3, \dots, 9$ over the 8-letter alphabet $\{B, N, A, D, O, H, V, Z\}$.
- `C9a/BlockDAG.lean`: 106-node 4-block factored DAG (8 templates and 49 `K4a` 4-block products) assembling the 140-block (700-dimensional) independent set `finalSet` of exact 360-digit cardinality `M_exact` (`finalSet_indep_and_card`).
- `C9a/PowerBound.lean`: Exact natural-number certification of `32588407947990178053791872645941782299736 ^ 700 < M_exact * 10 ^ (40 * 700)` via 14 exact rounded-up squaring and multiplication steps (`power_bound_700`).
- `Solution.lean` / `AxiomAudit.lean`: Top-level proof `solution` and `#print axioms solution` check.

### Arithmetic and Tactics

All trie-based independence checks, 5D/10D base set verifications, side-code checks, DAG cardinality computations, and the 14-step exact integer 700th-power inequality are verified inside the Lean 4.36.0 kernel using `decide` (without `native_decide`); structural preservation lemmas use `simp`, `omega`, `ring`, and `linarith`.

## Scope & Limitations

- The formalization proves the exact finite-dimensional existence inequality in `Challenge.lean` unconditionally with zero external literature assumptions under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- By definition $\Theta(C_7) = \sup_{n \ge 1} \alpha(C_7^{\boxtimes n})^{1/n}$, any independent set $S \subseteq V(C_7^{\boxtimes 700})$ implies $\Theta(C_7) \ge |S|^{1/700}$; `Challenge.lean` formalizes the finite-dimensional witness inequality directly rather than the real-valued supremum $\Theta(C_7)$.
- Offline combinatorial search for the 8-letter $k = 3, \dots, 9$ flat side codes and 106-node DAG schedule lies outside Lean; every independence and cardinality statement is verified inside Lean 4.36.0.
- The lower bound $> 3.258840794799$ remains below the Lovász upper bound $\approx 3.3177$ and does not determine the exact value of $\Theta(C_7)$.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Licensed under **Apache-2.0** (see [LICENSE](../LICENSE) and [NOTICE](../NOTICE)). The 5-dimensional base independent sets (`I0`, `X`, `PH`, `PV`, private pairs) and `S2a`/`K4a` substitution rules are adapted from `spectra-research/shannon-capacity-lean` (Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam, Apache-2.0, commit `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`).
