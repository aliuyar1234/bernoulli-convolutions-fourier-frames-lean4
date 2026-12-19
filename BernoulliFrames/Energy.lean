module

public import BernoulliFrames.Walsh
public import BernoulliFrames.Filter

/-! Prefix energies and a Bessel bound for Walsh packets modulated
by a function of the digits beyond the prefix. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace BernoulliFrames

def indices (n : ℕ) := (Finset.range n).powerset

theorem indices_mono : Monotone indices := fun _ _ h =>
  Finset.powerset_mono.mpr (Finset.range_mono h)

theorem indices_cofinal : Tendsto indices atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop (s.biUnion id))]
    with n hn t ht
  exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id ht |>.trans hn)

def P (n : ℕ) (f : H) : H :=
  ∑ s ∈ indices n, ⟪vec (W s), f⟫_ℂ • vec (W s)

def E (n : ℕ) (f : H) : ℝ := ∑ s ∈ indices n, ‖⟪vec (W s), f⟫_ℂ‖ ^ 2

theorem E_mono (f : H) : Monotone (fun n => E n f) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (indices_mono h) fun _ _ _ => sq_nonneg _

theorem E_nonneg (n : ℕ) (f : H) : 0 ≤ E n f := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem E_le (n : ℕ) (f : H) : E n f ≤ ‖f‖ ^ 2 := W_ortho.sum_inner_products_le f

theorem P_coeff {s : Finset ℕ} {n : ℕ} (f : H) (hs : s ∈ indices n) :
    ⟪vec (W s), P n f⟫_ℂ = ⟪vec (W s), f⟫_ℂ :=
  W_ortho.inner_right_sum (fun t => ⟪vec (W t), f⟫_ℂ) hs

theorem E_proj {l m : ℕ} (h : l ≤ m) (f : H) : E l (P m f) = E l f := by
  exact Finset.sum_congr rfl fun _ hs => by rw [P_coeff f (indices_mono h hs)]

theorem P_perp (u f : H) (n : ℕ) : ⟪P n u, f - P n f⟫_ℂ = 0 := by
  nth_rw 1 [P]
  rw [sum_inner]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [inner_smul_left,inner_sub_right,P_coeff f hs,sub_self,mul_zero]

theorem norm_P (n : ℕ) (f : H) : ‖P n f‖ ^ 2 = E n f := by
  have hc : ⟪P n f, P n f⟫_ℂ = (E n f : ℂ) := by
    nth_rw 1 [P]
    rw [sum_inner,E,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s hs => by
      rw [inner_smul_left,P_coeff f hs,← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]
  rw [inner_self_eq_norm_sq_to_K] at hc
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hc

theorem residual (n : ℕ) (f : H) : ‖f - P n f‖ ^ 2 = ‖f‖ ^ 2 - E n f := by
  have hc := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (P_perp f f n)
  simp only [add_sub_cancel,← sq,norm_P] at hc
  linarith

theorem P_lim (f : H) : Tendsto (fun n => P n f) atTop (𝓝 f) := by
  have h := basis.hasSum_repr f
  simp_rw [HilbertBasis.repr_apply_apply,basis_apply] at h
  exact h.comp indices_cofinal

theorem E_lim (f : H) : Tendsto (fun n => E n f) atTop (𝓝 (‖f‖ ^ 2)) := by
  simpa only [norm_P] using (P_lim f).norm.pow 2

def band (L : ℕ) (J : Finset ℕ) := indices L \ (off L J).powerset

theorem mem_band {L : ℕ} {s J : Finset ℕ} :
    s ∈ band L J ↔ s ∈ indices L ∧ ∃ i ∈ s, i ∈ J := by
  rw [band,Finset.mem_sdiff,Finset.mem_powerset]
  constructor
  · rintro ⟨hs,ht⟩
    refine ⟨hs,?_⟩
    by_contra! h
    exact ht fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hs hi,h i hi⟩
  · rintro ⟨hs,i,hi,hj⟩
    exact ⟨hs,fun ht => (Finset.mem_sdiff.mp (ht hi)).2 hj⟩

theorem band_lower {l n L : ℕ} (h : l ≤ n) (hL : n ≤ L) (f : H) :
    E n f - E l f ≤ ∑ s ∈ band L (Finset.Ico l n), ‖⟪vec (W s), f⟫_ℂ‖ ^ 2 := by
  unfold E
  rw [← Finset.sum_sdiff_eq_sub (indices_mono h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro s hs
  obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hs
  refine mem_band.mpr ⟨indices_mono hL hs,?_⟩
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr ht)
  exact ⟨i,hi,Finset.mem_Ico.mpr ⟨le_of_not_gt (mt Finset.mem_range.mpr hi'),
    Finset.mem_range.mp (Finset.mem_powerset.mp hs hi)⟩⟩

theorem twist_ortho {u : C(Bits,ℂ)} (hu : ∀ x, ‖u x‖ = 1) :
    Orthonormal ℂ (fun s => vec (u * W s)) := by
  rw [orthonormal_iff_ite]
  intro s t
  rw [← (orthonormal_iff_ite.mp W_ortho s t),inner_vec,inner_vec]
  apply MeasureTheory.integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [ContinuousMap.mul_apply,map_mul,mul_mul_mul_comm (conj (u x)) (conj (W s x)),
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hu,one_pow,
    Complex.ofReal_one,one_mul]

theorem band_upper {l n L : ℕ} (hL : n ≤ L) (f : H) {u : C(Bits,ℂ)}
    (hu : ∀ x, ‖u x‖ = 1) (hc : ∀ i < L, ∀ x, u (flip i x) = u x) :
    ∑ s ∈ band L (Finset.Ico l n), ‖⟪vec (u * W s), f⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 - E l f := by
  rw [← residual]
  refine le_of_eq_of_le ?_ ((twist_ortho hu).sum_inner_products_le (f - P l f)
    (s := band L (Finset.Ico l n)))
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨_,i,hi,hj⟩ := mem_band.mp hs
  obtain ⟨hil,hin⟩ := Finset.mem_Ico.mp hj
  have hp : ⟪vec (u * W s), P l f⟫_ℂ = 0 := by
    rw [P,inner_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hit : i ∉ t := fun h => Nat.not_lt_of_ge hil
      (Finset.mem_range.mp (Finset.mem_powerset.mp ht h))
    rw [inner_smul_right,W_perp hi hit u (hc i (hin.trans_le hL)),mul_zero]
  rw [inner_sub_right,hp,sub_zero]

end BernoulliFrames
