module

public import BernoulliFrames.Variation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Int.Interval

/-! Every nontrivial resonance is a simple zero of some derivative of
the discrepancy. Stratify by derivative, local inverse bound and rational
interval. In each stratum `3^L` short intervals cover all the roots. -/
public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace BernoulliFrames

private theorem inverse_slope {f : ℝ → ℝ} {x : ℝ} (h : f x = 0) (hd : deriv f x ≠ 0) :
    ∃ M : ℕ, ∀ᶠ y in 𝓝 x, dist y x ≤ M * ‖f y‖ := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hd)
  have ht := (hasDerivAt_iff_tendsto_slope.mp (differentiableAt_of_deriv_ne_zero hd).hasDerivAt).norm
  refine ⟨m+1,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (ht.eventually (lt_mem_nhds hm))] with y hy
  by_cases he : y = x
  · simp [he,h]
  · specialize hy he
    rw [slope_def_field,h,sub_zero,norm_div,div_lt_div_iff₀ (by positivity)
      (norm_pos_iff.mpr (sub_ne_zero.mpr he)),one_mul,mul_comm] at hy
    rw [dist_eq_norm,Nat.cast_add_one]
    exact hy.le

private def regular (p : ℕ →₀ ℤ) (a b : ℝ) (j M : ℕ) (r : ℝ) (u v : Bits) : Prop :=
  0 < a ∧ b < 1/3 ∧ r ∈ Ioo a b ∧
  iteratedDeriv j (series p).sum r = iteratedDeriv j (series (digits u v)).sum r ∧
  ∀ t ∈ Ioo a b, dist t r ≤ M * ‖iteratedDeriv j (series p).sum t -
    iteratedDeriv j (series (digits u v)).sum t‖

private theorem stratify {r : ℝ} (hr : Small r) (p : ℕ →₀ ℤ) (u v : Bits)
    (he : (series p).sum r = code r u - code r v) (hn : ⇑p ≠ digits u v) :
    ∃ (a b : ℚ) (j M : ℕ), regular p a b j M r u v := by
  let f := (series p).sum - (series (digits u v)).sum
  have hp := analytic_series (poly_radius p)
  have hz := analytic_series (series_radius (digits_bound u v))
  have h : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.pos],hr.lt_one⟩
  have hf : AnalyticAt ℝ f r := (hp r h).sub (hz r h)
  have h0 : f r = 0 := sub_eq_zero.mpr (he.trans (hr.digits_sum u v).symm)
  have hfin : analyticOrderAt f r ≠ ⊤ := by
    intro ht
    apply hn
    apply series_inj (poly_radius p) (series_radius (digits_bound u v)) h
    filter_upwards [analyticOrderAt_eq_top.mp ht] with x hx using sub_eq_zero.mp hx
  obtain ⟨n,ho⟩ := ENat.ne_top_iff_exists.mp hfin
  cases n with
  | zero => exact False.elim ((hf.analyticOrderAt_ne_zero.mpr h0) (by simpa using ho.symm))
  | succ j =>
    obtain ⟨hl,hd⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp ho.symm
    rw [iteratedDeriv_succ] at hd
    have hj := hl j (Nat.lt_succ_self _)
    obtain ⟨M,hM⟩ := inverse_slope hj hd
    obtain ⟨l,w,⟨hlr,hrw⟩,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp hM
    obtain ⟨a,ha,har⟩ := exists_rat_btwn (max_lt hlr hr.pos)
    obtain ⟨b,hrb,hb⟩ := exists_rat_btwn (lt_min hrw hr.third)
    obtain ⟨hla,ha⟩ := max_lt_iff.mp ha
    obtain ⟨hbw,hb⟩ := lt_min_iff.mp hb
    have diff (t) (ht : t ∈ Ioo (-1 : ℝ) 1) : iteratedDeriv j f t =
        iteratedDeriv j (series p).sum t - iteratedDeriv j (series (digits u v)).sum t :=
      iteratedDeriv_sub (hp _ ht).contDiffAt (hz _ ht).contDiffAt
    refine ⟨a,b,j,M,ha,hb,⟨har,hrb⟩,sub_eq_zero.mp ((diff r h).symm.trans hj),fun t ht => ?_⟩
    rw [← diff t ⟨by linarith [ht.1],by linarith [ht.2]⟩]
    exact hw ⟨hla.trans ht.1,ht.2.trans hbw⟩

private abbrev Prefix (L : ℕ) := Fin L → Icc (-1 : ℤ) 1

private def headDigits (L : ℕ) (u v : Bits) : Prefix L := fun i =>
  ⟨digits u v i, by exact_mod_cast abs_le.mp (digits_bound u v i)⟩

private theorem regular_null (p : ℕ →₀ ℤ) (a b : ℝ) (j M : ℕ) :
    volume {r | ∃ u v, regular p a b j M r u v} = 0 := by
  let S := {r | ∃ u v, regular p a b j M r u v}
  rcases S.eq_empty_or_nonempty with he|⟨r,u,v,ha,hb,hr,_⟩
  · change volume S = 0
    rw [he,measure_empty]
  obtain ⟨q,hbq,hq⟩ := exists_between hb
  have hb0 := ha.trans (hr.1.trans hr.2)
  have hq0 := hb0.trans hbq
  obtain ⟨C,hC⟩ := common_prefix hb0 hbq ⟨hq0,hq⟩ j
  have ht : Tendsto (fun L : ℕ => ENNReal.ofReal (2 * M * C * (3*q)^L)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 3*q) (by linarith)).const_mul
        (2 * M * C))
  apply le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards with L
  let cell (s : Prefix L) := {t | ∃ x y, regular p a b j M t x y ∧ headDigits L x y = s}
  have cover : S ⊆ ⋃ s, cell s := by
    rintro t ⟨x,y,hxy⟩
    exact mem_iUnion.mpr ⟨_,x,y,hxy,rfl⟩
  have bound (s) : volume (cell s) ≤ ENNReal.ofReal (2 * (M * (C * q^L))) := by
    rcases (cell s).eq_empty_or_nonempty with he|⟨x,u,v,⟨_,_,_,_,hx⟩,hs⟩
    · simp [he]
    rw [← Real.volume_closedBall x]
    apply measure_mono
    rintro y ⟨u',v',⟨_,_,hy,he,_⟩,hs'⟩
    apply (hx y hy).trans
    rw [he,norm_sub_rev]
    refine mul_le_mul_of_nonneg_left (hC y ⟨ha.trans hy.1,hy.2⟩ u v u' v' L ?_) (by positivity)
    exact fun i hi => congrArg Subtype.val (congrFun (hs.trans hs'.symm) ⟨i,hi⟩)
  refine ((measure_mono cover).trans (measure_iUnion_fintype_le volume cell)).trans
    ((Finset.sum_le_sum fun s _ => bound s).trans_eq ?_)
  have hcard : Fintype.card (Prefix L) = 3^L := by
    unfold Prefix
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_Icc,Int.card_Icc]
    rfl
  rw [Finset.sum_const,Finset.card_univ,hcard,← ENNReal.ofReal_nsmul,nsmul_eq_mul]
  push_cast
  congr 1
  rw [mul_pow]
  ring

theorem ae_good : ∀ᵐ r : ℝ, Small r → Good r := by
  have h : ∀ᵐ r : ℝ, ∀ (p : ℕ →₀ ℤ) (a b : ℚ) (j M : ℕ),
      ¬ ∃ u v, regular p a b j M r u v := by
    simp only [ae_all_iff]
    intro p a b j M
    simpa only [ae_iff,not_not] using regular_null p a b j M
  filter_upwards [h] with r hr hs
  refine ⟨hs,fun p u v he => ?_⟩
  by_contra hn
  obtain ⟨a,b,j,M,hreg⟩ := stratify hs p u v he hn
  exact hr p a b j M ⟨u,v,hreg⟩

theorem good_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1/3) :
    ∃ r ∈ Ioo a b, Good r := by
  by_contra! hn
  refine (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
    (measure_mono_null ?_ (ae_iff.mp ae_good))
  intro r hr h
  exact hn r hr (h ⟨ha.trans_lt hr.1,hr.2.trans_le hb⟩)

end BernoulliFrames
