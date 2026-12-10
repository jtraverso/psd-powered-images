# Powered images of sparse positive semidefinite cones (Paper III) — Lean formalization

Lean 4 formalization of the main results of

> Juan Pablo Traverso Gianini, *Powered images of sparse positive semidefinite cones: convexity,
> block decompositions, and computational complexity*, Paper III, Preprint 1.0 (December 8,
> 2026), [doi:10.5281/zenodo.24989840](https://doi.org/10.5281/zenodo.24989840).

Toolchain `leanprover/lean4:v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`.

## Layout

| Module | Content |
|---|---|
| `PSDPoweredSpec` | The definitions of the statements (Mathlib only). Imported by the Solution. |
| `PSDPoweredChallenge` | The same definitions verbatim, plus the 18 statements with `sorry` (Mathlib only). |
| `PSDPoweredSolution` | The 18 statements, proved as thin wrappers over the library `PSDPowered`. |
| `PSDPowered/*` | The library (37 modules, namespace `PSDPowered`). |

Dependency (lake `require`, repository root, no `subDir`):
[jtraverso/edmonds-matching-polytope](https://github.com/jtraverso/edmonds-matching-polytope) at
`94dd85abf873f58861bb0ab5bd24a83079c7a149` — Edmonds' matching polytope theorem
(PALOMAR-2026-10-28-000010) and the Paper II modules `MatchingPolytope.PSD*`
(PALOMAR-2026-12-10-000051). They are imported, not copied. Because that package also has
modules named `Challenge` and `Solution`, the modules here are named `PSDPoweredChallenge` and
`PSDPoweredSolution`.

## Statements (`comparator.json`)

| Paper | Lean (`PSDPoweredImages.`) |
|---|---|
| Theorem 3.1 | `isPolytope_powerHull_iff` |
| Corollary 3.2 | `isPolytope_powerHull_iff_eq_matchingHull` |
| Theorem 4.1 | `theorem_4_1` |
| Proposition 2.2 | `mem_sqTri_iff_lift` |
| Lemma 4.2 | `convex_powTri` |
| Theorem 5.2 | `block_assignment_identity_blocks` |
| Theorem 6.1 | `theorem_6_1_blocks` |
| Corollary 6.2 | `corollary_6_2_cactus`, `corollary_6_2_blocks` |
| Identity (8.1) | `identity_8_1` |
| Theorem 7.2 (reduction) | `reduction_attained_iff`, `reductionValue_eq_card_iff` |
| Theorem 7.3 (gadget) | `gadget_identity`, `gadgetObjective_le`, `gadget_complete`, `gadget_sound`, `gadget_gap` |
| Appendix A | `two_prism` |

Not formalized: Lemma 2.1, Propositions 2.3, 2.4 and 5.3, Theorem 7.1, the NP-hardness parts of
Theorems 7.2 and 7.3, Proposition 7.4, Theorem 8.1 with (8.2)–(8.4), and the size count of
Corollary 6.2. See `formalization.yaml` for the scope and the deviations from the paper.

## Axioms

Only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` outside the Challenge.

## License

Apache-2.0 (see `LICENSE`). Copyright (c) 2026 Juan Pablo Traverso Gianini.
