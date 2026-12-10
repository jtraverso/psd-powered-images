/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.PolyFace
public import PSDPowered.HighExponent

/-!
# Non-polyhedrality below exponent two (Paper III, Theorem 3.1, case `0 < r < 2`)

If a vertex `v` has two neighbours `a ≠ b`, the face of `H_r(G)` where all other edge
coordinates vanish is the curved set `{x, y ≥ 0 : x^{2/r} + y^{2/r} ≤ 1}`. Every point
`P_α = (α^r, (1-α²)^{r/2})`, `0 < α < 1`, is the unique maximizer on that face of the linear
functional `α^{2-r} x + β^{2-r} y` (strict convexity of `u ↦ u^{2/r}`), so it belongs to every
finite generating set of `H_r(G)`.

* `PSDPowered.tangent_lt`: strict tangent-line inequality for `u ↦ u^p`, `p > 1`.
* `PSDPowered.star_scalar`: the supporting-line inequality on the quarter `ℓ^{2/r}` ball.
* `PSDPowered.not_isPolytope_powerHull_of_lt_two`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The tangent line of `u ↦ u^p` (`p ≥ 1`) at `u₀ > 0` lies below the graph. -/
theorem tangent_le {u0 u p : ℝ} (hu0 : 0 < u0) (hu : 0 ≤ u) (hp : 1 ≤ p) :
    u0 ^ p + p * u0 ^ (p - 1) * (u - u0) ≤ u ^ p := by
  have hσ : -1 ≤ u / u0 - 1 := by have := div_nonneg hu hu0.le; linarith
  have hb := one_add_mul_self_le_rpow_one_add hσ hp
  rw [add_sub_cancel, Real.div_rpow hu hu0.le] at hb
  have hpow : 0 < u0 ^ p := Real.rpow_pos_of_pos hu0 p
  have key : u0 ^ p + p * u0 ^ (p - 1) * (u - u0) = u0 ^ p * (1 + p * (u / u0 - 1)) := by
    rw [Real.rpow_sub_one hu0.ne']
    field_simp
  rw [key]
  calc u0 ^ p * (1 + p * (u / u0 - 1)) ≤ u0 ^ p * (u ^ p / u0 ^ p) :=
        mul_le_mul_of_nonneg_left hb hpow.le
    _ = u ^ p := by field_simp

/-- Strict version for `p > 1` and `u ≠ u₀`. -/
theorem tangent_lt {u0 u p : ℝ} (hu0 : 0 < u0) (hu : 0 ≤ u) (hp : 1 < p) (hne : u ≠ u0) :
    u0 ^ p + p * u0 ^ (p - 1) * (u - u0) < u ^ p := by
  have hσ : -1 ≤ u / u0 - 1 := by have := div_nonneg hu hu0.le; linarith
  have hσ0 : u / u0 - 1 ≠ 0 := by
    intro h; apply hne
    have : u / u0 = 1 := by linarith
    rwa [div_eq_one_iff_eq hu0.ne'] at this
  have hb := one_add_mul_self_lt_rpow_one_add hσ hσ0 hp
  rw [add_sub_cancel, Real.div_rpow hu hu0.le] at hb
  have hpow : 0 < u0 ^ p := Real.rpow_pos_of_pos hu0 p
  have key : u0 ^ p + p * u0 ^ (p - 1) * (u - u0) = u0 ^ p * (1 + p * (u / u0 - 1)) := by
    rw [Real.rpow_sub_one hu0.ne']
    field_simp
  rw [key]
  calc u0 ^ p * (1 + p * (u / u0 - 1)) < u0 ^ p * (u ^ p / u0 ^ p) :=
        mul_lt_mul_of_pos_left hb hpow
    _ = u ^ p := by field_simp

theorem rpow_rpow_two_div {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) : (x ^ r) ^ (2 / r) = x ^ 2 := by
  rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hr.ne', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- One coordinate of the supporting-line inequality. -/
theorem star_coord {α s r : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hr : 0 < r) (hr2 : r < 2) :
    α ^ (2 - r) * s ^ r ≤ α ^ 2 + (s ^ 2 - α ^ 2) / (2 / r) ∧
      (s ≠ α → α ^ (2 - r) * s ^ r < α ^ 2 + (s ^ 2 - α ^ 2) / (2 / r)) := by
  have hp : 1 < 2 / r := by rw [lt_div_iff₀ hr]; linarith
  have hu0 : 0 < α ^ r := Real.rpow_pos_of_pos hα r
  have hu : 0 ≤ s ^ r := Real.rpow_nonneg hs r
  have e1 : (α ^ r) ^ (2 / r) = α ^ 2 := rpow_rpow_two_div hα.le hr
  have e2 : (s ^ r) ^ (2 / r) = s ^ 2 := rpow_rpow_two_div hs hr
  have e3 : (α ^ r) ^ (2 / r - 1) = α ^ (2 - r) := by
    rw [← Real.rpow_mul hα.le]; congr 1; field_simp
  have e4 : α ^ (2 - r) * α ^ r = α ^ 2 := by
    rw [← Real.rpow_add hα, sub_add_cancel, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hp0 : 0 < 2 / r := by positivity
  constructor
  · have h := tangent_le hu0 hu hp.le
    rw [e1, e2, e3] at h
    have e5 : (α ^ (2 - r) * s ^ r - α ^ 2) * (2 / r) =
        2 / r * α ^ (2 - r) * (s ^ r - α ^ r) := by rw [← e4]; ring
    have : α ^ (2 - r) * s ^ r - α ^ 2 ≤ (s ^ 2 - α ^ 2) / (2 / r) := by
      rw [le_div_iff₀ hp0, e5]; linarith
    linarith
  · intro hne
    have hne' : s ^ r ≠ α ^ r := by
      intro h; apply hne
      have := congrArg (fun z => z ^ r⁻¹) h
      rwa [Real.rpow_rpow_inv hs hr.ne', Real.rpow_rpow_inv hα.le hr.ne'] at this
    have h := tangent_lt hu0 hu hp hne'
    rw [e1, e2, e3] at h
    have e5 : (α ^ (2 - r) * s ^ r - α ^ 2) * (2 / r) =
        2 / r * α ^ (2 - r) * (s ^ r - α ^ r) := by rw [← e4]; ring
    have : α ^ (2 - r) * s ^ r - α ^ 2 < (s ^ 2 - α ^ 2) / (2 / r) := by
      rw [lt_div_iff₀ hp0, e5]; linarith
    linarith

/-- **The supporting line of the curved face.** For `α, β > 0` with `α² + β² = 1` and
`s, t ≥ 0` with `s² + t² ≤ 1`: `α^{2-r} s^r + β^{2-r} t^r ≤ 1`, with equality only at
`(s, t) = (α, β)`. -/
theorem star_scalar {α β s t r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ^ 2 + β ^ 2 = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 ≤ 1) (hr : 0 < r) (hr2 : r < 2) :
    α ^ (2 - r) * s ^ r + β ^ (2 - r) * t ^ r ≤ 1 ∧
      (α ^ (2 - r) * s ^ r + β ^ (2 - r) * t ^ r = 1 → s = α ∧ t = β) := by
  have hp0 : 0 < 2 / r := by positivity
  obtain ⟨h1, h1s⟩ := star_coord hα hs hr hr2
  obtain ⟨h2, h2s⟩ := star_coord hβ ht hr hr2
  have hsum : (s ^ 2 - α ^ 2) / (2 / r) + (t ^ 2 - β ^ 2) / (2 / r) ≤ 0 := by
    rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le
  refine ⟨by linarith, fun heq => ⟨?_, ?_⟩⟩
  · by_contra hne; have := h1s hne; linarith
  · by_contra hne; have := h2s hne; linarith

/-- **Theorem 3.1, case `0 < r < 2`.** A vertex with two distinct neighbours makes `H_r(G)`
non-polyhedral. -/
theorem not_isPolytope_powerHull_of_lt_two (G : SimpleGraph V) {r : ℝ} (hr : 0 < r)
    (hr2 : r < 2) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ¬ IsPolytope (powerHull G r) := by
  classical
  rintro ⟨F, hFfin, hF⟩
  have hva : v ≠ a := G.ne_of_adj ha
  have hvb : v ≠ b := G.ne_of_adj hb
  set ea : G.edgeSet := ⟨s(v, a), G.mem_edgeSet.2 ha⟩
  set eb : G.edgeSet := ⟨s(v, b), G.mem_edgeSet.2 hb⟩
  have hsab : (s(v, a) : Sym2 V) ≠ s(v, b) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h2⟩
    · exact hab h
    · subst h2; exact G.irrefl ha
  have heab : ea ≠ eb := fun h => hsab (congrArg Subtype.val h)
  -- the linear functionals
  let T : Finset G.edgeSet := Finset.univ.filter fun e => e ≠ ea ∧ e ≠ eb
  let g : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ := ∑ e ∈ T, LinearMap.proj e
  have hg : ∀ x, g x = ∑ e ∈ T, x e := by
    intro x; simp [g, LinearMap.sum_apply]
  let φ : ℝ → (G.edgeSet → ℝ) →ₗ[ℝ] ℝ := fun α =>
    (α ^ (2 - r)) • LinearMap.proj ea + ((Real.sqrt (1 - α ^ 2)) ^ (2 - r)) • LinearMap.proj eb
  have hφ : ∀ α x, φ α x = α ^ (2 - r) * x ea + (Real.sqrt (1 - α ^ 2)) ^ (2 - r) * x eb := by
    intro α x; simp [φ]
  let P : ℝ → G.edgeSet → ℝ := fun α e =>
    if (e : Sym2 V) = s(v, a) then α ^ r
    else if (e : Sym2 V) = s(v, b) then (Real.sqrt (1 - α ^ 2)) ^ r else 0
  have hQnn : ∀ x ∈ powerImage G r, ∀ e, 0 ≤ x e := fun x hx e =>
    (powerImage_subset_cube G hr hx e).1
  have hgQ : ∀ x ∈ powerImage G r, 0 ≤ g x := by
    intro x hx; rw [hg]; exact Finset.sum_nonneg fun e _ => hQnn x hx e
  -- points of `Q_r` on the face
  have hface : ∀ x ∈ powerImage G r, g x = 0 → ∀ e, e ≠ ea → e ≠ eb → x e = 0 := by
    intro x hx hgx e hea heb
    rw [hg] at hgx
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hQnn x hx e).1 hgx e
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hea, heb⟩)
  have hfaceA : ∀ A, Feasible G A →
      (∀ i j (h : G.Adj i j), (fun e : G.edgeSet => e ≠ ea ∧ e ≠ eb)
        ⟨s(i, j), G.mem_edgeSet.2 h⟩ → A i j = 0) → A a b = 0 := by
    intro A hA hz
    by_cases hadj : G.Adj a b
    · refine hz a b hadj ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg Subtype.val h
        simp only [ea, Sym2.eq_iff] at this
        rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
        · subst h1; exact G.irrefl ha
        · subst h2; exact G.irrefl hb
      · have := congrArg Subtype.val h
        simp only [eb, Sym2.eq_iff] at this
        rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
        · subst h1; exact G.irrefl ha
        · exact hab h1
    · exact hA.2.2 a b hadj
  -- the bound and uniqueness on the face, for each `α ∈ (0, 1)`
  have hbound : ∀ α, 0 < α → α < 1 → ∀ x ∈ powerImage G r, g x = 0 →
      φ α x ≤ 1 ∧ (φ α x = 1 → x = P α) := by
    intro α hα0 hα1 x hx hgx
    obtain ⟨A, hA, hxA⟩ := hx
    have hz : ∀ i j (h : G.Adj i j), (fun e : G.edgeSet => e ≠ ea ∧ e ≠ eb)
        ⟨s(i, j), G.mem_edgeSet.2 h⟩ → A i j = 0 := by
      intro i j h ⟨h1, h2⟩
      have := hface x ⟨A, hA, hxA⟩ hgx _ h1 h2
      rw [hxA i j h] at this
      exact abs_eq_zero.1 ((Real.rpow_eq_zero (abs_nonneg _) hr.ne').1 this)
    have hab0 := hfaceA A hA hz
    have hbes := bessel_pair hA hva hvb hab hab0
    set β := Real.sqrt (1 - α ^ 2) with hβ
    have hβ0 : 0 < β := Real.sqrt_pos.2 (by nlinarith)
    have hαβ : α ^ 2 + β ^ 2 = 1 := by rw [hβ, Real.sq_sqrt (by nlinarith)]; ring
    have hsc := star_scalar hα0 hβ0 hαβ (abs_nonneg (A v a)) (abs_nonneg (A v b))
      (by rw [sq_abs, sq_abs]; exact hbes) hr hr2
    have hxa : x ea = |A v a| ^ r := hxA v a ha
    have hxb : x eb = |A v b| ^ r := hxA v b hb
    rw [hφ, hxa, hxb]
    refine ⟨hsc.1, fun heq => ?_⟩
    obtain ⟨hs, ht⟩ := hsc.2 heq
    funext e
    simp only [P]
    by_cases hea : e = ea
    · subst hea; rw [if_pos rfl, hxa, hs]
    · by_cases heb : e = eb
      · subst heb; rw [if_neg hsab.symm, if_pos rfl, hxb, ht]
      · rw [if_neg (fun h => hea (Subtype.ext h)), if_neg (fun h => heb (Subtype.ext h))]
        exact hface x ⟨A, hA, hxA⟩ hgx e hea heb
  -- `P α` is realized
  have hPmem : ∀ α, 0 < α → α < 1 → P α ∈ powerImage G r := by
    intro α hα0 hα1
    set β := Real.sqrt (1 - α ^ 2) with hβ
    have hβ0 : 0 < β := Real.sqrt_pos.2 (by nlinarith)
    have hαβ : α ^ 2 + β ^ 2 = 1 := by rw [hβ, Real.sq_sqrt (by nlinarith)]; ring
    let A : Matrix V V ℝ := fun i j =>
      if s(i, j) = s(v, a) then α else if s(i, j) = s(v, b) then β else 0
    have hAsymm : ∀ i j, A i j = A j i := by intro i j; simp only [A, Sym2.eq_swap]
    have hAsupp : ∀ i j, A i j ≠ 0 → i ∈ ({v, a, b} : Finset V) ∧ j ∈ ({v, a, b} : Finset V) := by
      intro i j h
      simp only [A] at h
      split_ifs at h with h1 h2
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact absurd rfl h
    refine ⟨A, ⟨IsHermitian.ext fun i j => by simp only [star_trivial]; exact hAsymm j i, ?_, ?_⟩,
      ?_⟩
    · rw [posSemidef_iff_quad]
      refine ⟨IsHermitian.ext fun i j => ?_, fun y => ?_⟩
      · simp only [Matrix.add_apply, star_trivial, hAsymm j i]
        by_cases h : i = j
        · subst h; rfl
        · rw [one_apply_ne h, one_apply_ne (Ne.symm h)]
      rw [quad_one_add_support A {v, a, b} hAsupp]
      simp only [Finset.sum_insert (show v ∉ ({a, b} : Finset V) by simp [hva, hvb]),
        Finset.sum_insert (show a ∉ ({b} : Finset V) by simp [hab]), Finset.sum_singleton]
      simp [A, Sym2.eq_iff, hva, hvb, hab, hva.symm, hvb.symm, hab.symm]
      have := sum_sq_three_le hva hvb hab y
      nlinarith [sq_nonneg (y v + α * y a + β * y b), sq_nonneg (β * y a - α * y b)]
    · intro i j h
      simp only [A]
      rw [if_neg, if_neg]
      · intro he; apply h
        have : s(i, j) ∈ G.edgeSet := he ▸ G.mem_edgeSet.2 hb
        exact G.mem_edgeSet.1 this
      · intro he; apply h
        have : s(i, j) ∈ G.edgeSet := he ▸ G.mem_edgeSet.2 ha
        exact G.mem_edgeSet.1 this
    · intro i j h
      simp only [P, A]
      split_ifs
      · rw [abs_of_pos hα0]
      · rw [abs_of_pos hβ0]
      · simp [Real.zero_rpow hr.ne']
  have hgP : ∀ α, g (P α) = 0 := by
    intro α
    rw [hg]
    refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 he
    simp only [P]
    rw [if_neg (fun h => h1 (Subtype.ext h)), if_neg (fun h => h2 (Subtype.ext h))]
  have hφP : ∀ α, 0 < α → α < 1 → φ α (P α) = 1 := by
    intro α hα0 hα1
    have hPa : P α ea = α ^ r := by simp [P, ea]
    have hPb : P α eb = (Real.sqrt (1 - α ^ 2)) ^ r := by simp [P, eb, hsab.symm]
    rw [hφ, hPa, hPb]
    have hβ0 : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have e : ∀ z : ℝ, 0 < z → z ^ (2 - r) * z ^ r = z ^ 2 := by
      intro z hz
      rw [← Real.rpow_add hz, sub_add_cancel, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [e α hα0, e _ hβ0, Real.sq_sqrt (by nlinarith)]
    ring
  -- every `P α` lies in `F`
  have hPF : ∀ α ∈ Set.Ioo (0 : ℝ) 1, P α ∈ F := by
    rintro α ⟨hα0, hα1⟩
    exact mem_of_unique_face hF.symm g (φ α) 1 hgQ (fun x hx hgx => (hbound α hα0 hα1 x hx hgx).1)
      (fun x hx hgx hφx => (hbound α hα0 hα1 x hx hgx).2 hφx) (hPmem α hα0 hα1) (hgP α)
      (hφP α hα0 hα1)
  have hinj : Set.InjOn P (Set.Ioo (0 : ℝ) 1) := by
    rintro α ⟨hα0, -⟩ α' ⟨hα0', -⟩ h
    have h1 := congrFun h ea
    have hPa : ∀ γ, P γ ea = γ ^ r := fun γ => by simp [P, ea]
    rw [hPa, hPa] at h1
    have := congrArg (fun z => z ^ r⁻¹) h1
    rwa [Real.rpow_rpow_inv hα0.le hr.ne', Real.rpow_rpow_inv hα0'.le hr.ne'] at this
  exact ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image hinj).mono
    (by rintro _ ⟨α, hα, rfl⟩; exact hPF α hα) hFfin

end PSDPowered
