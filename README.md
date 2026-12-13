# Shannon Capacity of $C_7$ Lower Bound (`C_9a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization constructing an explicit independent set $S \subseteq V(C_7^{\boxtimes 700})$ certifying the unconditional lower bound

$$\Theta(C_7) \ge \alpha(C_7^{\boxtimes 700})^{1/700} > 3.2588407947990178053791872645941782299736$$

for constant `9a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/9a.html), using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in proofs and zero `native_decide`.

## Provenance & Comparison Benchmarks

- **Adapted mathematical framework**: Adapts the Apache-2.0 5-dimensional base independent sets and `S2a`/`K4a` substitution rules of Buys, Polak, and Zuiddam (2026) ([arXiv:2607.29681](https://arxiv.org/abs/2607.29681), building on Polak and Schrijver 2019, [arXiv:1808.07438](https://arxiv.org/abs/1808.07438)) together with the 700-dimensional flat label side-code framework of Inan (2026) ([doi:10.5281/zenodo.24517880](https://doi.org/10.5281/zenodo.24517880)), extending it to an 8-letter alphabet (`{B,N,A,D,O,H,V,Z}`) across all side-code lengths $k = 3, \dots, 9$ and a re-optimized 106-node 4-block factored DAG.
- **Newly certified contribution**: Formalizes the explicit 700-dimensional independent-set witness and cardinality lower bound end-to-end inside Lean 4.36.0 + Mathlib.

## Repository Layout

- [`lower-bound-lean/`](lower-bound-lean/) — Complete Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `C9a/*.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `SHA256SUMS.txt`). See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the full proof architecture, verification tactics, and scope/limitations.
- `LICENSE` / `NOTICE` — Apache License 2.0 (`Apache-2.0`).

## Building

```bash
cd lower-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [Apache-2.0](LICENSE) (Apache License 2.0). See [NOTICE](NOTICE) for attribution notices.
