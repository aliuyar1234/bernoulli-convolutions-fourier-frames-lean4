module

public import BernoulliFrames.Forms

/-! Decompose the ideal block into modulated Walsh packets. The zero
frequency of the half-width tent supplies half of the lower estimate. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace BernoulliFrames

variable {r : ℝ}

def Small.wave (hr : Small r) (L : ℕ) (k : ℤ) : C(Bits,ℂ) :=
  ⟨fun x => χ k (code r (drop L x)), (fourier k).continuous.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (hr.continuous.comp (by unfold drop; fun_prop)))⟩

theorem Small.wave_apply (hr : Small r) (L : ℕ) (k : ℤ) (x : Bits) :
    hr.wave L k x = χ k (code r (drop L x)) := rfl

@[simp] theorem Small.wave_norm (hr : Small r) (L : ℕ) (k : ℤ) (x : Bits) :
    ‖hr.wave L k x‖ = 1 := χ_norm _ _

@[simp] theorem Small.wave_zero (hr : Small r) (L : ℕ) : hr.wave L 0 = 1 := by
  ext1 x
  exact fourier_zero

theorem Small.wave_flip (hr : Small r) (L : ℕ) (k : ℤ) (i : ℕ) (hi : i < L) (x : Bits) :
    hr.wave L k (flip i x) = hr.wave L k x := by
  have he : drop L (flip i x) = drop L x := by
    funext j
    simp [drop,flip,show L+j ≠ i by omega]
  simp only [wave_apply,he]

theorem Small.gram_wave (hr : Small r) (k : ℤ) (x y : Bits) :
    gram (hr.wave 0 k) x y = χ k (code r x - code r y) := by
  have hd (z : Bits) : drop 0 z = z := by funext i; simp [drop]
  simp only [gram,wave_apply,hd,χ_sub]

theorem vec_unit {v : C(Bits,ℂ)} (hv : ∀ x, ‖v x‖ = 1) : ‖vec v‖ = 1 := by
  have h : ⟪vec v,vec v⟫_ℂ = 1 := by
    rw [inner_vec]
    simp_rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hv]
    simp
  rw [inner_self_eq_norm_sq_to_K] at h
  have hs : ‖vec v‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_one]
    exact h
  nlinarith [norm_nonneg (vec v)]

private theorem half_sum : HasSum (tentWeight (1/2)) 1 := by
  simpa [tent] using Complex.hasSum_re (tent_series (by norm_num : (0 : ℝ) < 1/2) le_rfl 0)

private theorem half_zero : tentWeight (1/2) 0 = 1/2 := by
  norm_num [tentWeight,coef,χ,fourier_zero,intervalIntegral.integral_const,
    Complex.real_smul,norm_div]

def packet (r : ℝ) (L : ℕ) (s : Finset ℕ) : Kernel :=
  fun x y => gram (W s) x y * (tail r L x y : ℂ)

theorem Small.packet_series (hr : Small r) (L : ℕ) (s : Finset ℕ) :
    Smooth (packet r L s) ∧ ∀ f : H, HasSum
      (fun k => tentWeight (1/2) k * ‖⟪vec (hr.wave L k * W s), f⟫_ℂ‖ ^ 2)
      (form (packet r L s) f) := by
  refine (gram_series (tentWeight_pos (by norm_num : (0 : ℝ) < 1/2))
    (u := fun k => hr.wave L k * W s) (K := packet r L s) (by simp) ?_).2
  intro x y
  let t := code r (drop L x) - code r (drop L y)
  have ht : |t| ≤ 1/2 := (hr.diff _ _).trans hr.d_lt.le
  have he : tail r L x y = tent (1/2) t := by
    rw [tent,(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by rwa [abs_one]),
      max_eq_left (by linarith)]
    change 1 - 2 * |t| = _
    ring
  rw [packet,he]
  refine ((tent_series (by norm_num : (0 : ℝ) < 1/2) le_rfl t).mul_left
    (gram (W s) x y)).congr_fun fun k => ?_
  simp only [t,χ_sub,gram,ContinuousMap.mul_apply,wave_apply,map_mul]
  ring

def ideal (r : ℝ) (L : ℕ) (J : Finset ℕ) : Kernel := fun x y =>
  (↑((grid (Finset.range L) x y - grid (off L J) x y) * tail r L x y) : ℂ)

theorem ideal_eq (r : ℝ) (L : ℕ) (J : Finset ℕ) :
    ideal r L J = fun x y => ∑ s ∈ band L J, packet r L s x y := by
  funext x y
  have hs : (off L J).powerset ⊆ (Finset.range L).powerset :=
    Finset.powerset_mono.mpr Finset.sdiff_subset
  simp only [ideal,Complex.ofReal_mul,Complex.ofReal_sub,grid_expand,packet,← Finset.sum_mul,
    band,Finset.sum_sdiff_eq_sub hs,indices,sub_mul]

theorem Small.ideal_bounds (hr : Small r) {l n L : ℕ} (h : l ≤ n) (hL : n ≤ L) :
    Smooth (ideal r L (Finset.Ico l n)) ∧ ∀ f : H,
      (1/2) * (E n f - E l f) ≤ form (ideal r L (Finset.Ico l n)) f ∧
      form (ideal r L (Finset.Ico l n)) f ≤ ‖f‖ ^ 2 - E l f := by
  rw [ideal_eq]
  let S := band L (Finset.Ico l n)
  have hc (s) (_ : s ∈ S) := (hr.packet_series L s).1
  refine ⟨continuous_finsetSum S hc,fun f => ?_⟩
  rw [form_sum S (packet r L) hc]
  have hs := hasSum_sum (s := S) (fun s _ => (hr.packet_series L s).2 f)
  have hp := tentWeight_pos (by norm_num : (0 : ℝ) < 1/2)
  constructor
  · have ht := (hs.summable.le_tsum 0 (fun k _ => Finset.sum_nonneg
      fun _ _ => mul_nonneg (hp k) (sq_nonneg _))).trans_eq hs.tsum_eq
    simp only [half_zero,Small.wave_zero,one_mul,← Finset.mul_sum] at ht
    exact (mul_le_mul_of_nonneg_left (band_lower h hL f) (by norm_num : (0 : ℝ) ≤ 1/2)).trans ht
  · refine (hasSum_le (fun k => ?_) hs (half_sum.mul_right (‖f‖ ^ 2 - E l f))).trans_eq (one_mul _)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (band_upper (l := l) hL f (hr.wave_norm L k)
      (hr.wave_flip L k)) (hp k)

end BernoulliFrames
