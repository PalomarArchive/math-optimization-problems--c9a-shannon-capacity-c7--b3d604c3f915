# A Lower Bound on the Shannon Capacity of $C_7$

We construct in Lean 4.36.0 (`Mathlib v4.36.0`) an explicit independent set $S \subseteq V(C_7^{\boxtimes 700})$ giving the lower bound

$$C_9 = \Theta(C_7) \ge \alpha(C_7^{\boxtimes 700})^{1/700} > 3.2588407947990178053791872645941782299736$$

for [`teorth/optimizationproblems` entry `9a`](https://teorth.github.io/optimizationproblems/constants/9a.html). The solution uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); see [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the proof architecture, attribution, and verification instructions.

## Provenance

The construction uses the 5-dimensional base independent sets and `S2a`/`S3b`/`K4a` substitution tables from Buys, Polak, and Zuiddam (2026, Apache-2.0, `spectra-research/shannon-capacity-lean`), the 10-dimensional exchange pairs (`c7/exchanges.txt`) and 700-dimensional flat side-code framework of Emirhan Inan (2026, CC BY 4.0, [doi:10.5281/zenodo.24517880](https://doi.org/10.5281/zenodo.24517880)), and the 322-point factor `Z` previously appearing in `[C7Edit2026]` and `[LVfa2026]`. On that foundation, this repository re-selects the side-code lists for lengths $k = 3, \dots, 9$, the template realizations, and the 106-node block DAG, and verifies the resulting 700-dimensional independent set and cardinality bound in Lean 4.

## Repository Layout

- [`lower-bound-lean/`](lower-bound-lean/) — Lean 4.36.0 sources, build configuration, `formalization.yaml`, `comparator.json`, `SHA256SUMS.txt`, and verification instructions.
- [`LICENSE`](LICENSE) / [`NOTICE`](NOTICE) — Licensing and third-party attribution notices.

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build
lake build AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

Original Lean code and components adapted from `spectra-research/shannon-capacity-lean` are licensed under [Apache-2.0](LICENSE). The 10-dimensional exchange pairs in `lower-bound-lean/C9a/Exchange10DData.lean` are adapted from Emirhan Inan (`c7/exchanges.txt`) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [`NOTICE`](NOTICE) for complete attribution details.
