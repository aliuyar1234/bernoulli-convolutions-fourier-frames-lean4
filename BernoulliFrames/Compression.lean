module

public import BernoulliFrames.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Uniform truncation on a finite-dimensional test space, followed by
rounding down to integer multiplicities. No assumption on the total
mass of `w` is needed. -/
public section
noncomputable section
open Filter Topology Metric
open scoped InnerProductSpace
namespace BernoulliFrames.Sampling

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {v : ℤ → G} {w : ℤ → ℝ}

@[expose] def Weighted (v : ℤ → G) (w : ℤ → ℝ) := ∀ x : G,
  Summable (fun k => w k * ‖⟪v k,x⟫_ℂ‖ ^ 2) ∧
  (1/4) * ‖x‖ ^ 2 ≤ ∑' k, w k * ‖⟪v k,x⟫_ℂ‖ ^ 2 ∧
  ∑' k, w k * ‖⟪v k,x⟫_ℂ‖ ^ 2 ≤ 6 * ‖x‖ ^ 2

private theorem truncate [FiniteDimensional ℂ G] (hp : ∀ k, 0 ≤ w k) (h : Weighted v w) :
    ∃ s : Finset ℤ, ∀ x : G, (1/8) * ‖x‖ ^ 2 ≤ ∑ k ∈ s, w k * ‖⟪v k,x⟫_ℂ‖ ^ 2 := by
  let : ProperSpace G := FiniteDimensional.proper ℂ G
  let U (s : Finset ℤ) := {x : G | 1/8 < ∑ k ∈ s, w k * ‖⟪v k,x⟫_ℂ‖ ^ 2}
  have ho (s) : IsOpen (U s) := isOpen_lt continuous_const (by fun_prop)
  have hc : sphere (0:G) 1 ⊆ ⋃ s, U s := by
    intro x hx
    have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
    have ht : 1/8 < ∑' k, w k * ‖⟪v k,x⟫_ℂ‖ ^ 2 := by
      apply lt_of_lt_of_le _ (h x).2.1
      norm_num [hn]
    obtain ⟨s,hs⟩ := ((h x).1.hasSum.eventually (lt_mem_nhds ht)).exists
    exact Set.mem_iUnion.mpr ⟨s,hs⟩
  have hm : Monotone U := by
    intro s t hst x hx
    exact lt_of_lt_of_le hx (Finset.sum_le_sum_of_subset_of_nonneg hst
      fun k _ _ => mul_nonneg (hp k) (sq_nonneg _))
  obtain ⟨s,hs⟩ := (isCompact_sphere (0:G) 1).elim_directed_cover U ho hc hm.directed_le
  refine ⟨s,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have hy : (‖x‖ : ℂ)⁻¹ • x ∈ sphere (0:G) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℂ) hx
  have ht : 1/8 < ∑ k ∈ s, w k * ‖⟪v k,(‖x‖ : ℂ)⁻¹ • x⟫_ℂ‖ ^ 2 := hs hy
  simp only [inner_smul_right,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hn,mul_pow,inv_pow,mul_left_comm (w _) ((‖x‖ ^ 2)⁻¹),← Finset.mul_sum] at ht
  rw [← div_eq_inv_mul,lt_div_iff₀ (by positivity)] at ht
  exact ht.le

private theorem copies (w : ℤ → ℝ) (hp : ∀ k, 0 ≤ w k) (s : Finset ℤ) (a : ℝ) (ha : 0 < a) :
    ∃ (ι : Type) (_ : Fintype ι) (key : ι → ℤ), ∀ F : ℤ → ℝ, (∀ k, 0 ≤ F k) →
      16*a * (∑ k ∈ s, w k * F k) - (∑ k ∈ s, F k) ≤ ∑ i, F (key i) ∧
      ∑ i, F (key i) ≤ 16*a * ∑ k ∈ s, w k * F k := by
  let n (k : ℤ) := ⌊16*a * w k⌋₊
  let ι := Σ k : s, Fin (n k)
  refine ⟨ι,inferInstance,fun i => i.1.val,fun F hf => ?_⟩
  have h : (∑ i : ι, F i.1.val) = ∑ k ∈ s, (n k : ℝ) * F k := by
    rw [Fintype.sum_sigma,← Finset.sum_coe_sort s (fun k => (n k : ℝ) * F k)]
    simp
  rw [h,Finset.mul_sum,← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc,← sub_one_mul]
    exact mul_le_mul_of_nonneg_right (by unfold n; linarith [Nat.lt_floor_add_one (16*a*w k)])
      (hf k)
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) (hp k))) (hf k)

private theorem rounded [FiniteDimensional ℂ G] (hv : ∀ k, ‖v k‖ ≤ 1) (hp : ∀ k, 0 ≤ w k)
    (h : Weighted v w) (x₀ : G) (hx : ‖x₀‖ = 1) {cost : ℤ → ℝ} (hn : ∀ k, 0 ≤ cost k)
    (hc : ∀ s : Finset ℤ, ∑ k ∈ s, w k * cost k ≤ 1/(32*C)) :
    ∃ (ι : Type) (key : ι → ℤ) (S : Finset ι), (∑ i ∈ S, cost (key i) ≤ 1) ∧
      ∀ x : G, 25 * ‖x‖ ^ 2 ≤ ∑ i ∈ S, ‖⟪v (key i),x⟫_ℂ‖ ^ 2 ∧
        ∑ i ∈ S, ‖⟪v (key i),x⟫_ℂ‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  classical
  obtain ⟨s,hs⟩ := truncate hp h
  let a : ℝ := s.card + 101
  have ha : 100 < a := by unfold a; linarith [(Nat.cast_nonneg (α := ℝ) s.card)]
  have ha' : 0 < a := by linarith
  obtain ⟨ι,inst,key,hk⟩ := copies w hp s a ha'
  have bounds (x : G) : a * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪v (key i),x⟫_ℂ‖ ^ 2 ∧
      ∑ i, ‖⟪v (key i),x⟫_ℂ‖ ^ 2 ≤ 96 * a * ‖x‖ ^ 2 := by
    obtain ⟨hl,hu⟩ := hk (fun k => ‖⟪v k,x⟫_ℂ‖ ^ 2) (fun _ => sq_nonneg _)
    have hb : ∑ k ∈ s, ‖⟪v k,x⟫_ℂ‖ ^ 2 ≤ (s.card : ℝ) * ‖x‖ ^ 2 := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _)
        ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv k))) 2
    have ht := ((h x).1.sum_le_tsum s (fun k _ => mul_nonneg (hp k) (sq_nonneg _))).trans (h x).2.2
    constructor
    · refine le_trans ?_ hl
      have hcard : (s.card : ℝ) ≤ a := by unfold a; linarith
      linarith [mul_le_mul_of_nonneg_left (hs x) ha'.le,
        mul_le_mul_of_nonneg_right hcard (sq_nonneg ‖x‖)]
    · exact hu.trans ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 16*a)).trans_eq (by ring))
  have hcost : 2*C * (∑ i, cost (key i)) ≤ a := by
    have hC := C_pos
    have ht := (hk cost hn).2.trans (mul_le_mul_of_nonneg_left (hc s) (by positivity))
    apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*C by positivity)).trans_eq
    field_simp
    norm_num
  obtain ⟨S,hS,hb⟩ := select (fun i => v (key i)) a ha (fun _ => hv _) bounds x₀ hx _ hcost
  exact ⟨ι,key,S,hS,hb⟩

theorem compression (hv : ∀ k, ‖v k‖ = 1) (hp : ∀ k, 0 ≤ w k) (h : Weighted v w)
    (V : Submodule ℂ G) [FiniteDimensional ℂ V] (hV : v 0 ∈ V)
    {cost : ℤ → ℝ} (hn : ∀ k, 0 ≤ cost k)
    (hc : ∀ s : Finset ℤ, ∑ k ∈ s, w k * cost k ≤ 1/(32*C)) :
    ∃ (ι : Type) (key : ι → ℤ) (S : Finset ι), (∑ i ∈ S, cost (key i) ≤ 1) ∧
      ∀ x ∈ V, 25 * ‖x‖ ^ 2 ≤ ∑ i ∈ S, ‖⟪v (key i),x⟫_ℂ‖ ^ 2 ∧
        ∑ i ∈ S, ‖⟪v (key i),x⟫_ℂ‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  let u (k : ℤ) := V.orthogonalProjectionOnto (v k)
  have hu (k) : ‖u k‖ ≤ 1 := (V.norm_orthogonalProjectionOnto_apply_le _).trans_eq (hv k)
  have hw : Weighted u w := by
    intro x
    simpa only [u,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,Submodule.norm_coe]
      using h (x : G)
  obtain ⟨ι,key,S,hS,hb⟩ := rounded hu hp hw ⟨v 0,hV⟩ (hv 0) hn hc
  refine ⟨ι,key,S,hS,fun x hx => ?_⟩
  simpa only [u,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using! hb ⟨x,hx⟩

end BernoulliFrames.Sampling
