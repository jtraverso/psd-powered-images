/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.ThetaMain
public import PSDPowered.ThetaFree
public import PSDPowered.Blocks
public import PSDPowered.TrianglePowerPiece
public import PSDPowered.HighExponent

/-!
# Theorem 4.1 (Paper III): convexity of `Q_r(G)`, all exponent rows

* `0 < r < 1`: convex iff `G` is a forest;
* `r = 1`: convex iff `G` has no theta subgraph, iff (for a nonempty vertex type) `G` is a cactus;
* `1 < r ≤ 2`: convex iff `G` is a disjoint union of stars and triangles;
* `r > 2`: convex iff `G` is a matching (maximum degree at most one).

For `r = 1`: `PSDPowered.isCactus_of_nonsep` builds a cactus cover from the block list of
`PSDPowered.exists_blocks` once every nonseparable vertex set with at least three vertices carries
an induced cycle, which holds in theta-free graphs (`PSDPowered.isCycleSet_of_nonsep`). The
converse "cactus ⇒ no theta" is obtained analytically: a cactus has a convex `Q₁`, a theta does
not. The cactus form needs `Nonempty V` (a `PSDPowered.CactusCover` stores cyclic orders
`ℕ → V`); for an empty vertex type `Q₁` is convex by the forest row.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph whose nonseparable vertex sets with at least three vertices all carry induced cycles is
a cactus (the cover is the block list of `PSDPowered.exists_blocks`). -/
theorem isCactus_of_nonsep (G : SimpleGraph V) [Nonempty V]
    (h : ∀ B : Finset V, Nonsep G B → 3 ≤ B.card → ∃ v : ℕ → V, ∃ m, IsCycleSet G B v m) :
    IsCactus G := by
  classical
  obtain ⟨l, ht, hns, he, -, -⟩ := exists_blocks G
  let seq : Finset V → ℕ → V := fun B =>
    if hB : ∃ v : ℕ → V, ∃ m, IsCycleSet G B v m then hB.choose
    else fun _ => Classical.arbitrary V
  let len : Finset V → ℕ := fun B =>
    if hB : ∃ v : ℕ → V, ∃ m, IsCycleSet G B v m then hB.choose_spec.choose else 0
  refine ⟨⟨l, ht, he, seq, len, fun B hB => ?_⟩⟩
  by_cases hc : B.card ≤ 2
  · exact Or.inl hc
  · right
    have hB' : ∃ v : ℕ → V, ∃ m, IsCycleSet G B v m := h B (hns B hB) (by omega)
    simp only [seq, len, dif_pos hB']
    exact hB'.choose_spec.choose_spec

/-- A theta-free graph is a cactus. -/
theorem isCactus_of_isEmpty_theta (G : SimpleGraph V) [Nonempty V] (h : IsEmpty (Theta G)) :
    IsCactus G :=
  isCactus_of_nonsep G fun _ hB h3 => isCycleSet_of_nonsep h hB h3

/-- **Theorem 4.1, row `r = 1`.** `Q₁(G)` is convex iff `G` has no theta subgraph. -/
theorem convex_powerImage_one_iff (G : SimpleGraph V) :
    Convex ℝ (powerImage G 1) ↔ IsEmpty (Theta G) := by
  refine ⟨fun hc => ⟨fun T => T.not_convex_powerImage_one hc⟩, fun h => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact convex_powerImage_of_isAcyclic G (fun v => isEmptyElim v) one_pos le_rfl
  · exact convex_powerImage_one_of_cactus G (isCactus_of_isEmpty_theta G h)

/-- **Theorem 4.1, row `r = 1`, cactus form.** -/
theorem convex_powerImage_one_iff_isCactus (G : SimpleGraph V) [Nonempty V] :
    Convex ℝ (powerImage G 1) ↔ IsCactus G :=
  ⟨fun hc => isCactus_of_isEmpty_theta G ((convex_powerImage_one_iff G).1 hc),
    convex_powerImage_one_of_cactus G⟩

/-- **No theta ⇔ cactus** (for a nonempty vertex type). -/
theorem isCactus_iff_isEmpty_theta (G : SimpleGraph V) [Nonempty V] :
    IsCactus G ↔ IsEmpty (Theta G) :=
  (convex_powerImage_one_iff_isCactus G).symm.trans (convex_powerImage_one_iff G)

/-- **Theorem 4.1**, all rows as equivalences. -/
theorem theorem_4_1 (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ r : ℝ, 0 < r → r < 1 → (Convex ℝ (powerImage G r) ↔ G.IsAcyclic)) ∧
    (Convex ℝ (powerImage G 1) ↔ IsEmpty (Theta G)) ∧
    (Nonempty V → (Convex ℝ (powerImage G 1) ↔ IsCactus G)) ∧
    (∀ r : ℝ, 1 < r → r ≤ 2 → (Convex ℝ (powerImage G r) ↔ StarsAndTriangles G)) ∧
    (∀ r : ℝ, 2 < r → (Convex ℝ (powerImage G r) ↔ ∀ v, G.degree v ≤ 1)) :=
  ⟨fun _ hr0 hr1 => convex_powerImage_iff_isAcyclic G hr0 hr1,
    convex_powerImage_one_iff G,
    fun _ => convex_powerImage_one_iff_isCactus G,
    fun _ hr1 hr2 => convex_powerImage_iff_of_one_lt G hr1 hr2,
    fun _ hr => convex_powerImage_iff_of_two_lt G hr⟩

end PSDPowered
