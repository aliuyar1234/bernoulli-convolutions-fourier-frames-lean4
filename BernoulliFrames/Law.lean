module

public import BernoulliFrames.Weighted

/-! The symmetric random series in Fu–Song–Wang (1.2) and Fourier
coefficients on the real line. Pullback by the random variable is an
isometry, so the product-space estimates apply to every `L²` class. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace BernoulliFrames

def signed (r d : ℝ) (x : Bits) : ℝ :=
  ∑' i : ℕ, d * (if x i then 1 else -1) * r^(i+1) / 2

def bernoulli (r d : ℝ) : Measure ℝ := prob.map (signed r d)

def exponential (t x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t * x)

def coeff {μ : Measure ℝ} (f : Lp ℂ 2 μ) (t : ℝ) : ℂ :=
  ∫ x, conj (exponential t x) * f x ∂μ

def IsFourierFrame (μ : Measure ℝ) (Λ : Set ℝ) : Prop :=
  Λ.Countable ∧ ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ f : Lp ℂ 2 μ,
    Summable (fun t : Λ => ‖coeff f t‖ ^ 2) ∧
    A * ‖f‖ ^ 2 ≤ ∑' t : Λ, ‖coeff f t‖ ^ 2 ∧
    ∑' t : Λ, ‖coeff f t‖ ^ 2 ≤ B * ‖f‖ ^ 2

def HasFourierFrame (μ : Measure ℝ) : Prop := ∃ Λ : Set ℝ, IsFourierFrame μ Λ

variable {r d : ℝ}

theorem Small.signed_eq (hr : Small r) (d : ℝ) (x : Bits) :
    signed r d x = d * (code r x - D r/2) := by
  refine HasSum.tsum_eq ?_
  refine (((hr.summable x).hasSum.sub (hr.geo.div_const 2)).mul_left d).congr_fun fun i => ?_
  cases x i <;> simp [bit] <;> ring

theorem Small.signed_mp (hr : Small r) (d : ℝ) :
    MeasurePreserving (signed r d) prob (bernoulli r d) := by
  refine ⟨?_,rfl⟩
  simp_rw [funext (hr.signed_eq d)]
  exact (continuous_const.mul (hr.continuous.sub continuous_const)).measurable

theorem Small.probability (hr : Small r) (d : ℝ) : IsProbabilityMeasure (bernoulli r d) := by
  constructor
  rw [bernoulli,Measure.map_apply (hr.signed_mp d).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

theorem Small.signed_exp (hr : Small r) (hd : 0 < d) (k : ℤ) (x : Bits) :
    exponential (k/d) (signed r d x) = hr.wave 0 k x * conj (χ k (D r/2)) := by
  have hz : drop 0 x = x := by funext i; simp [drop]
  rw [Small.wave_apply,hz,← χ_sub,χ,fourier_coe_apply,exponential,hr.signed_eq]
  push_cast
  have h : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  congr 1
  field_simp

theorem Small.coeff_eq (hr : Small r) (hd : 0 < d) (k : ℤ) (f : Lp ℂ 2 (bernoulli r d)) :
    ‖coeff f (k/d)‖ = ‖⟪hr.tone k,Lp.compMeasurePreserving _ (hr.signed_mp d) f⟫_ℂ‖ := by
  have hm : AEStronglyMeasurable (fun y => conj (exponential (k/d) y) * f y) (bernoulli r d) := by
    refine AEStronglyMeasurable.mul ?_ (Lp.aestronglyMeasurable f)
    apply Continuous.aestronglyMeasurable
    unfold exponential
    fun_prop
  have he : coeff f (k/d) = χ k (D r/2) *
      ⟪hr.tone k,Lp.compMeasurePreserving _ (hr.signed_mp d) f⟫_ℂ := by
    refine (integral_map (hr.signed_mp d).measurable.aemeasurable hm).trans ?_
    rw [Small.tone,integral_inner_vec,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving f (hr.signed_mp d)] with x hx
    rw [hx,Function.comp_apply,hr.signed_exp hd,map_mul,starRingEnd_self_apply]
    ring
  rw [he,norm_mul,χ_norm,one_mul]

theorem Small.transfer (hr : Small r) (hd : 0 < d) {S : Set ℤ} {A B : ℝ}
    (hA : 0 < A) (hB : A ≤ B)
    (h : ∀ f : H, Summable (fun k : S => ‖⟪hr.tone k,f⟫_ℂ‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ ∑' k : S, ‖⟪hr.tone k,f⟫_ℂ‖ ^ 2 ∧
      ∑' k : S, ‖⟪hr.tone k,f⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2) :
    IsFourierFrame (bernoulli r d) ((fun k : ℤ => (k:ℝ)/d) '' S) := by
  let e := fun k : ℤ => (k:ℝ)/d
  have he : Function.Injective e := fun _ _ eq => Int.cast_injective ((div_left_inj₀ hd.ne').mp eq)
  let E := Equiv.Set.image e S he
  refine ⟨S.to_countable.image e,A,B,hA,hB,fun f => ?_⟩
  have ht := h (Lp.compMeasurePreserving _ (hr.signed_mp d) f)
  have hc (k : S) : ‖coeff f (E k)‖ =
      ‖⟪hr.tone k,Lp.compMeasurePreserving _ (hr.signed_mp d) f⟫_ℂ‖ := hr.coeff_eq hd k f
  let F := fun t : (e '' S) => ‖coeff f t‖ ^ 2
  rw [← E.summable_iff (f := F),← E.tsum_eq F]
  simpa only [F,Function.comp_def,hc,Lp.norm_compMeasurePreserving] using ht

end BernoulliFrames
