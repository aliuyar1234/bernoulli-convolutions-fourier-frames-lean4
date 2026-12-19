module

public import BernoulliFrames.Cutoff
public import Mathlib.Analysis.Fourier.AddCircle

/-! The tent is the autocorrelation of a pulse. Parseval gives its
pointwise Fourier series, including the endpoints of its support. -/
@[expose] public section
noncomputable section
open Set MeasureTheory AddCircle
open scoped ComplexConjugate InnerProductSpace
namespace BernoulliFrames

def χ (k : ℤ) (t : ℝ) := fourier k (t : Torus)

@[simp] theorem χ_zero (k : ℤ) : χ k 0 = 1 := fourier_eval_zero k

@[simp] theorem χ_norm (k : ℤ) (t : ℝ) : ‖χ k t‖ = 1 := by
  exact Circle.norm_coe _

theorem χ_add (k : ℤ) (x y : ℝ) : χ k (x+y) = χ k x * χ k y := by
  simp only [χ, fourier_apply, AddCircle.coe_add, smul_add, toCircle_add, Circle.coe_mul]

theorem χ_sub (k : ℤ) (x y : ℝ) : χ k (x-y) = χ k x * conj (χ k y) := by
  rw [sub_eq_add_neg, χ_add]
  simp only [χ, fourier_apply, AddCircle.coe_neg, smul_neg, fourier_neg']

theorem χ_conj (k : ℤ) (t : ℝ) : χ (-k) t = conj (χ k t) := fourier_neg

def pulse (h x : ℝ) : ℝ → ℂ := (Ioc x (x+h)).indicator fun _ => 1

theorem pulse_overlap {h x y : ℝ} (hx : x ∈ Icc 0 (1-h)) :
    (∫ t in Ioc (0 : ℝ) 1, conj (pulse h x t) * pulse h y t) = (↑(max (h-|x-y|) 0) : ℂ) := by
  have hh : (fun t => conj (pulse h x t) * pulse h y t) =
      (Ioc x (x+h) ∩ Ioc y (y+h)).indicator (fun _ => (1 : ℂ)) := by
    ext t
    by_cases hx : t ∈ Ioc x (x+h) <;> by_cases hy : t ∈ Ioc y (y+h) <;>
      simp [pulse, indicator, hx, hy]
  have hs : Ioc x (x+h) ∩ Ioc y (y+h) ⊆ Ioc 0 1 :=
    inter_subset_left.trans (Ioc_subset_Ioc hx.1 (by linarith [hx.2]))
  rw [hh, setIntegral_indicator (measurableSet_Ioc.inter measurableSet_Ioc),
    inter_eq_self_of_subset_right hs, Ioc_inter_Ioc, setIntegral_const, Real.volume_real_Ioc,
    Complex.real_smul, mul_one]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left (by linarith : x+h ≤ y+h), max_eq_right hxy,
      abs_of_nonpos (by linarith : x-y ≤ 0)]
    ring_nf
  · rw [min_eq_right (by linarith : y+h ≤ x+h), max_eq_left hyx,
      abs_of_nonneg (by linarith : 0 ≤ x-y)]
    ring_nf

private theorem pulse_mem (h x : ℝ) : MemLp (liftIoc 1 0 (pulse h x)) 2 haarAddCircle := by
  apply MemLp.haarAddCircle
  apply MemLp.memLp_liftIoc
  exact (memLp_const (1 : ℂ)).indicator measurableSet_Ioc.nullMeasurableSet

private theorem pulse_inner {h x y : ℝ} (hx : x ∈ Icc 0 (1-h)) :
    ⟪(pulse_mem h x).toLp, (pulse_mem h y).toLp⟫_ℂ = (↑(max (h-|x-y|) 0) : ℂ) := by
  rw [L2.inner_def, ← pulse_overlap hx]
  have aux : (∫ t, ⟪((pulse_mem h x).toLp _) t, ((pulse_mem h y).toLp _) t⟫_ℂ ∂haarAddCircle) =
      ∫ t, conj (liftIoc 1 0 (pulse h x) t) * liftIoc 1 0 (pulse h y) t ∂haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [(pulse_mem h x).coeFn_toLp, (pulse_mem h y).coeFn_toLp] with t ht ht'
    rw [ht,ht',RCLike.inner_apply']
  rw [aux,integral_haarAddCircle, inv_one, one_smul, ← AddCircle.integral_preimage 1 0,zero_add]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' : t ∈ Ioc (0 : ℝ) (0+1) := by simpa using ht
  simp only [liftIoc_coe_apply ht']

def coef (h : ℝ) (k : ℤ) := ∫ t in (0 : ℝ)..h, χ (-k) t

private theorem pulse_coeff {h x : ℝ} (hh : 0 < h) (hx : x ∈ Icc 0 (1-h)) (k : ℤ) :
    ⟪fourierBasis k, (pulse_mem h x).toLp⟫_ℂ = conj (χ k x) * coef h k := by
  rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr,
    fourierCoeff_congr_ae (pulse_mem h x).coeFn_toLp, fourierCoeff_eq_intervalIntegral _ _ 0,
    div_one,one_smul,zero_add,intervalIntegral.integral_of_le zero_le_one]
  have aux : Ioc x (x+h) ⊆ Ioc 0 1 := Ioc_subset_Ioc hx.1 (by linarith [hx.2])
  trans ∫ t in Ioc (0 : ℝ) 1, (Ioc x (x+h)).indicator (χ (-k)) t
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht' : t ∈ Ioc (0 : ℝ) (0+1) := by simpa using ht
    rw [liftIoc_coe_apply ht']
    by_cases hu : t ∈ Ioc x (x+h) <;> simp [hu, pulse, χ, smul_eq_mul]
  · rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right aux,
      ← intervalIntegral.integral_of_le (by linarith : x ≤ x+h),coef,
      ← intervalIntegral.integral_const_mul]
    have eq := intervalIntegral.integral_comp_add_left (a := 0) (b := h) (χ (-k)) x
    rw [add_zero] at eq
    rw [← eq]
    simp_rw [χ_add, χ_conj]

def tentWeight (h : ℝ) (k : ℤ) := ‖coef h k‖ ^ 2 / h

theorem tentWeight_pos {h : ℝ} (hp : 0 < h) (k : ℤ) : 0 ≤ tentWeight h k := by
  unfold tentWeight
  positivity

theorem tent_series {h : ℝ} (hp : 0 < h) (hb : h ≤ 1/2) (t : ℝ) :
    HasSum (fun k => (tentWeight h k : ℂ) * χ k t) (↑(tent h t) : ℂ) := by
  let s := t - round t
  let x := max s 0
  let y := max (-s) 0
  have hs : |s| ≤ 1/2 := abs_sub_round t
  have hx : x ∈ Icc 0 (1-h) := ⟨le_max_right _ _, max_le (by linarith [(abs_le.mp hs).2])
    (by linarith)⟩
  have hy : y ∈ Icc 0 (1-h) := ⟨le_max_right _ _, max_le (by linarith [(abs_le.mp hs).1])
    (by linarith)⟩
  have hxy : x-y = s := by simp [x,y,max_def]; split_ifs <;> linarith
  have hc : (↑(x-y) : Torus) = (t : Torus) := by
    have hround : (↑((round t : ℤ) : ℝ) : Torus) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round t, by simp⟩
    rw [hxy, show s = t - round t from rfl, AddCircle.coe_sub,
      hround,sub_zero]
  have hnorm : ‖(t : Torus)‖ = |x-y| := by
    rw [← hc,(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr]
    rwa [hxy,abs_one]
  have hz : tent h t = max (h-|x-y|) 0 / h := by
    rw [tent,hnorm,← max_div_div_right hp.le,sub_div,div_self hp.ne',zero_div]
  have H := (fourierBasis.hasSum_inner_mul_inner (pulse_mem h x).toLp
    (pulse_mem h y).toLp).div_const (h : ℂ)
  rw [pulse_inner hx] at H
  rw [hz,Complex.ofReal_div]
  refine H.congr_fun fun k => ?_
  rw [← inner_conj_symm, pulse_coeff hp hx, pulse_coeff hp hy, map_mul,starRingEnd_self_apply]
  have hχ : χ k t = χ k x * conj (χ k y) := by rw [← χ_sub]; exact congrArg (fourier k) hc.symm
  rw [hχ,tentWeight,Complex.ofReal_div,← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]
  ring

end BernoulliFrames
