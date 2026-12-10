/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Gluing
public import PSDPowered.StarPiece
public import PSDPowered.TrianglePiece
public import PSDPowered.PathFour
public import PSDPowered.Forest
public import PSDPowered.HighExponent

/-!
# Theorem 4.1: the rows proved so far

* `PSDPowered.StarsAndTriangles`: every connected component is a triangle or a star (an
  isolated vertex and a single edge are stars). `PSDPowered.starsAndTriangles_iff_P4Free`: this
  is equivalent to having no path on four distinct vertices (the combinatorial lemma of §4.1).
* `PSDPowered.convex_powerImage_iff_two`: **Theorem 4.1, row `r = 2`.**
  `Q₂(G)` is convex iff `G` is a disjoint union of stars and triangles.
* `PSDPowered.starsAndTriangles_of_convex`: **row `1 < r ≤ 2`, necessity.**
* `PSDPowered.convex_powerImage_of_stars`: **row `1 < r ≤ 2`, sufficiency for stars**
  (disjoint unions of stars, any `0 < r ≤ 2`). The triangle components for `1 < r < 2` need
  Lemma 4.2 (pending).
* `PSDPowered.convex_powerImage_of_isAcyclic` (file `Forest`): **row `0 < r < 1`,
  sufficiency**, also valid at `r = 1`.
* `PSDPowered.convex_powerImage_iff_of_two_lt` (file `HighExponent`): **row `r > 2`.**
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every connected component is a triangle or a star. -/
def StarsAndTriangles (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, (∃ u w z, G.Adj u w ∧ G.Adj u z ∧ G.Adj w z ∧ compSet G v = {u, w, z}) ∨
    ∃ c, c ∈ compSet G v ∧ ∀ i j, i ∈ compSet G v → j ∈ compSet G v → G.Adj i j → i = c ∨ j = c

/-- **§4.1, combinatorial lemma.** A graph is a disjoint union of stars and triangles iff it has
no path on four distinct vertices. -/
theorem starsAndTriangles_iff_P4Free (G : SimpleGraph V) [DecidableRel G.Adj] :
    StarsAndTriangles G ↔ P4Free G := by
  constructor
  · intro h a b c d hab hbc hcd hac hbd had
    have hb : b ∈ compSet G a := mem_compSet.2 hab.reachable
    have hc : c ∈ compSet G a := mem_compSet.2 (hab.reachable.trans hbc.reachable)
    have hd : d ∈ compSet G a :=
      mem_compSet.2 ((hab.reachable.trans hbc.reachable).trans hcd.reachable)
    have ha : a ∈ compSet G a := mem_compSet.2 (SimpleGraph.Reachable.refl a)
    have hab' := G.ne_of_adj hab
    have hbc' := G.ne_of_adj hbc
    have hcd' := G.ne_of_adj hcd
    rcases h a with ⟨u, w, z, -, -, -, hT⟩ | ⟨c', -, hS⟩
    · rw [hT] at ha hb hc hd
      have hsub : ({a, b, c, d} : Finset V) ⊆ {u, w, z} := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      have h4 : ({a, b, c, d} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab', hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc', hbd]), Finset.card_pair hcd']
      have h3 := Finset.card_le_card hsub
      have : ({u, w, z} : Finset V).card ≤ 3 := Finset.card_le_three
      omega
    · rcases hS a b ha hb hab with rfl | rfl
      · rcases hS b c hb hc hbc with h1 | rfl
        · exact hab' h1.symm
        · exact hac rfl
      · rcases hS c d hc hd hcd with rfl | rfl
        · exact hbc' rfl
        · exact hbd rfl
  · intro hG v
    exact hG.piece v

/-- Sufficiency for `r = 2`. -/
theorem convex_powerImage_two_of_P4Free (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : P4Free G) : Convex ℝ (powerImage G 2) := by
  refine convex_powerImage_of_pieces G (by norm_num) (compList G) (compList_disjoint G)
    (compList_cover G) fun k => ?_
  obtain ⟨v, hv⟩ := compList_mem G k
  rw [hv]
  rcases hG.piece v with ⟨u, w, z, huw, huz, hwz, hT⟩ | ⟨c, hc, hS⟩
  · rw [hT]; exact convex_localImage_triangle huw huz hwz
  · exact convex_localImage_star G (by norm_num) le_rfl ⟨hc, hS⟩

/-- **Theorem 4.1, row `r = 2`.** -/
theorem convex_powerImage_iff_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    Convex ℝ (powerImage G 2) ↔ StarsAndTriangles G := by
  rw [starsAndTriangles_iff_P4Free]
  constructor
  · intro hconv a b c d hab hbc hcd hac hbd had
    exact not_convex_powerImage_of_path G (by norm_num) le_rfl hab hbc hcd hac hbd had hconv
  · exact convex_powerImage_two_of_P4Free G

/-- **Theorem 4.1, row `1 < r ≤ 2`, necessity.** -/
theorem starsAndTriangles_of_convex (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ}
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hconv : Convex ℝ (powerImage G r)) : StarsAndTriangles G := by
  rw [starsAndTriangles_iff_P4Free]
  intro a b c d hab hbc hcd hac hbd had
  exact not_convex_powerImage_of_path G hr1 hr2 hab hbc hcd hac hbd had hconv

/-- **Theorem 4.1, row `1 < r ≤ 2`, sufficiency for disjoint unions of stars** (valid for every
`0 < r ≤ 2`). -/
theorem convex_powerImage_of_stars (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2) (hG : P4Free G)
    (htri : ∀ u w z, G.Adj u w → G.Adj u z → ¬ G.Adj w z) : Convex ℝ (powerImage G r) := by
  refine convex_powerImage_of_pieces G hr0 (compList G) (compList_disjoint G)
    (compList_cover G) fun k => ?_
  obtain ⟨v, hv⟩ := compList_mem G k
  rw [hv]
  rcases hG.piece v with ⟨u, w, z, huw, huz, hwz, -⟩ | ⟨c, hc, hS⟩
  · exact absurd hwz (htri u w z huw huz)
  · exact convex_localImage_star G hr0 hr2 ⟨hc, hS⟩

/-- **Theorem 4.1, rows `1 < r ≤ 2` and `r = 2` combined, conditional form.** If the squared
triangle is convex at exponent `r` (Lemma 4.2, proved here for `r = 2` only), then `Q_r(G)` is
convex for every disjoint union of stars and triangles. -/
theorem convex_powerImage_of_starsAndTriangles (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2)
    (htri : ∀ u w z : V, G.Adj u w → G.Adj u z → G.Adj w z →
      Convex ℝ (localImage G r {u, w, z}))
    (hG : StarsAndTriangles G) : Convex ℝ (powerImage G r) := by
  rw [starsAndTriangles_iff_P4Free] at hG
  refine convex_powerImage_of_pieces G hr0 (compList G) (compList_disjoint G)
    (compList_cover G) fun k => ?_
  obtain ⟨v, hv⟩ := compList_mem G k
  rw [hv]
  rcases hG.piece v with ⟨u, w, z, huw, huz, hwz, hT⟩ | ⟨c, hc, hS⟩
  · rw [hT]; exact htri u w z huw huz hwz
  · exact convex_localImage_star G hr0 hr2 ⟨hc, hS⟩

end PSDPowered
