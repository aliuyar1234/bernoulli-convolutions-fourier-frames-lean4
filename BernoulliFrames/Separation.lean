module

public import BernoulliFrames.Coding
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Topology.GDelta.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Instances.Real.Lemmas

/-! Separate each finite integer combination of powers from the signed
digit set, except for literal agreement. Compactness gives the Gδ property.
`Generic` proves that the exceptional set is null. -/
@[expose] public section
noncomputable section
open Filter Set Topology FormalMultilinearSeries
open scoped NNReal ENNReal
namespace BernoulliFrames

def series (a : ℕ → ℤ) := ofScalars ℝ (fun i => (a i : ℝ))

theorem series_eq (a : ℕ → ℤ) (r : ℝ) :
    (series a).sum r = ∑' i, (a i : ℝ) * r^i := by
  exact ofScalars_sum_eq (fun i => (a i : ℝ)) r

theorem series_radius {a : ℕ → ℤ} {C : ℝ} (h : ∀ i, |(a i : ℝ)| ≤ C) :
    1 ≤ (series a).radius := by
  simpa using (series a).le_radius_of_bound (r := 1) C
    (fun i => by simpa [series, ofScalars_norm, Real.norm_eq_abs] using h i)

theorem poly_radius (p : ℕ →₀ ℤ) : 1 ≤ (series p).radius := by
  obtain ⟨c, hc⟩ := (p.finite_range.image (fun i : ℤ => |(i : ℝ)|)).bddAbove
  exact series_radius (C := c) (fun i => hc ⟨_, ⟨i, rfl⟩, rfl⟩)

private theorem contains {a : ℕ → ℤ} (ha : 1 ≤ (series a).radius) :
    Ioo (-1 : ℝ) 1 ⊆ Metric.eball 0 (series a).radius := by
  intro x hx
  apply lt_of_lt_of_le _ ha
  rw [edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff
    (by norm_num : (0 : ℝ) < 1)]
  exact abs_lt.mpr hx

theorem analytic_series {a : ℕ → ℤ} (ha : 1 ≤ (series a).radius) :
    AnalyticOnNhd ℝ (series a).sum (Ioo (-1 : ℝ) 1) :=
  (series a).analyticOnNhd.mono (contains ha)

theorem series_inj {a b : ℕ → ℤ} (ha : 1 ≤ (series a).radius) (hb : 1 ≤ (series b).radius)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (he : (series a).sum =ᶠ[𝓝 x] (series b).sum) : a = b := by
  have h := (analytic_series ha).eqOn_of_preconnected_of_eventuallyEq
    (analytic_series hb) isPreconnected_Ioo hx he
  have h0 := ((series a).hasFPowerSeriesOnBall (zero_lt_one.trans_le ha))
    |>.hasFPowerSeriesAt
  have h1 := ((series b).hasFPowerSeriesOnBall (zero_lt_one.trans_le hb))
    |>.hasFPowerSeriesAt
  have eq := h0.eq_formalMultilinearSeries_of_eventually h1
    (h.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)))
  funext i
  have := congrArg (fun s : FormalMultilinearSeries ℝ ℝ ℝ => s.coeff i) eq
  simpa [series, coeff_ofScalars] using this

theorem Small.digits_sum {r : ℝ} (hr : Small r) (x y : Bits) :
    (series (digits x y)).sum r = code r x - code r y := by
  rw [series_eq, code, code, ← (hr.summable x).tsum_sub (hr.summable y)]
  have hs : Summable (fun i => (digits x y i : ℝ) * r^i) := by
    rw [← summable_nat_add_iff 1]
    simpa [digits, sub_mul] using (hr.summable x).sub (hr.summable y)
  rw [hs.tsum_eq_zero_add]
  simp [digits, sub_mul]

structure Good (r : ℝ) : Prop extends Small r where
  uniqueMode : ∀ (p : ℕ →₀ ℤ) (x y : Bits),
    (series p).sum r = code r x - code r y → ⇑p = digits x y

private abbrev Region := Icc (0 : ℝ) (1/3)

private theorem code_cont : Continuous (fun z : Region × Bits => code z.1 z.2) := by
  have ha := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num)
  unfold code
  refine continuous_tsum (u := fun i : ℕ => (1/3 : ℝ)^(i+1)) (fun i => ?_)
    ((summable_nat_add_iff 1).mpr ha.summable) ?_
  · fun_prop
  · intro i z
    have h := bit_mul_bounds (pow_nonneg z.1.2.1 (i+1)) (z.2 i)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2.trans (pow_le_pow_left₀ z.1.2.1 z.1.2.2 _)

private def bad (p : ℕ →₀ ℤ) : Set ℝ :=
  {r | r ∈ Region ∧ (∃ x y, (series p).sum r = code r x - code r y) ∧ ¬ ∃ x y, ⇑p = digits x y}

private theorem closed_bad (p : ℕ →₀ ℤ) : IsClosed (bad p) := by
  by_cases h : ∃ x y, ⇑p = digits x y
  · simp [bad,h]
  let t : Set (Region × Bits × Bits) := {w |
    (series p).sum w.1 = code w.1 w.2.1 - code w.1 w.2.2}
  have hp : Continuous (fun w : Region × Bits × Bits => (series p).sum w.1) := by
    refine (analytic_series (poly_radius p)).continuousOn.comp_continuous (by fun_prop) ?_
    intro w
    exact ⟨by linarith [w.1.2.1],by linarith [w.1.2.2]⟩
  have ht : IsClosed t := isClosed_eq hp
    ((code_cont.comp (continuous_fst.prodMk continuous_snd.fst)).sub
      (code_cont.comp (continuous_fst.prodMk continuous_snd.snd)))
  have he : bad p = (fun w : Region × Bits × Bits => (w.1 : ℝ)) '' t := by
    ext r
    constructor
    · rintro ⟨hr,⟨x,y,he⟩,_⟩
      exact ⟨(⟨r,hr⟩,x,y),he,rfl⟩
    · rintro ⟨⟨u,x,y⟩,he,rfl⟩
      exact ⟨u.2,⟨x,y,he⟩,h⟩
  rw [he]
  exact (ht.isCompact.image (by fun_prop)).isClosed

theorem good_gdelta : IsGδ {r | Good r} := by
  have he : {r | Good r} = Ioo 0 (1/3) ∩ ⋂ p, (bad p)ᶜ := by
    ext r
    constructor
    · intro hr
      refine ⟨⟨hr.pos,hr.third⟩,mem_iInter.mpr fun p => ?_⟩
      rintro ⟨_,⟨x,y,h⟩,hn⟩
      exact hn ⟨x,y,hr.uniqueMode p x y h⟩
    · rintro ⟨hr,he⟩
      have hs : Small r := ⟨hr.1,hr.2⟩
      refine ⟨hs,fun p x y h => ?_⟩
      have hp : ∃ a b, ⇑p = digits a b := by
        by_contra hn
        exact mem_iInter.mp he p ⟨Ioo_subset_Icc_self hr,⟨x,y,h⟩,hn⟩
      obtain ⟨a,b,hab⟩ := hp
      rw [hab,hs.digits_sum] at h
      exact hab.trans (hs.unique h)
  rw [he]
  exact isOpen_Ioo.isGδ.inter (IsGδ.iInter_of_isOpen fun p => (closed_bad p).isOpen_compl)

end BernoulliFrames
