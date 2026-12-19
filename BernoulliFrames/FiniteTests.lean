module

public import BernoulliFrames.Compression
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! For each lower test, fix a finite witness *before* sampling. The
combined cost controls all requested tails at once. We test the upper
bound also on each original vector appearing in a witness, so deleting
repeated copies loses at most a factor `C` there. -/
public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace BernoulliFrames.Sampling

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {v : ℤ → G} {w : ℤ → ℝ}

@[expose] def part (v : ℤ → G) (m : ℤ → Bool) (x : G) (s : Finset ℤ) : ℝ :=
  ∑ k ∈ s, if m k then ‖⟪v k,x⟫_ℂ‖ ^ 2 else 0

private def leak (v : ℤ → G) (x : G) (F : Finset ℤ) (k : ℤ) : ℝ :=
  if k ∈ F then 0 else ‖⟪v k,x⟫_ℂ‖ ^ 2

private theorem leak_nonneg (v : ℤ → G) (x : G) (F : Finset ℤ) (k : ℤ) :
    0 ≤ leak v x F k := by unfold leak; split <;> positivity

private theorem small_tail (hp : ∀ k, 0 ≤ w k) (h : Weighted v w) (x : G) {δ : ℝ} (hd : 0 < δ) :
    ∃ F : Finset ℤ, ∀ s : Finset ℤ, ∑ k ∈ s, w k * leak v x F k ≤ δ := by
  let f := fun k => w k * ‖⟪v k,x⟫_ℂ‖ ^ 2
  have hs : Summable f := (h x).1
  obtain ⟨F,hF⟩ := (hs.hasSum.eventually (lt_mem_nhds (sub_lt_self (∑' k, f k) hd))).exists
  refine ⟨F,fun s => ?_⟩
  have he : ∑ k ∈ s, w k * leak v x F k = ∑ k ∈ s \ F, f k := by
    simp only [leak,mul_ite,mul_zero,Finset.sum_ite,Finset.sum_const_zero,zero_add,
      Finset.filter_notMem_eq_sdiff,f]
  have hu := hs.sum_le_tsum (F ∪ s) (fun k _ => mul_nonneg (hp k) (sq_nonneg _))
  rw [← Finset.sum_sdiff (Finset.subset_union_left : F ⊆ F ∪ s),Finset.union_sdiff_left] at hu
  change (∑' k, f k) - δ < ∑ k ∈ F, f k at hF
  rw [he]
  linarith

private theorem witnesses (hp : ∀ k, 0 ≤ w k) (h : Weighted v w) (g : ℕ → G) :
    ∃ F : ℕ → Finset ℤ, ∀ (A : Finset ℕ) (s : Finset ℤ),
      ∑ k ∈ s, w k * (∑ n ∈ A, leak v (g n) (F n) k) ≤ 1/(32*C) := by
  let δ := fun n : ℕ => 1/(64*C) * (1/2)^n
  have hd (n) : 0 < δ n := by unfold δ; have := C_pos; positivity
  have hsum : HasSum δ (1/(32*C)) := by
    have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (1/(64*C))
    convert hs using 1
    norm_num [C]
  choose F hf using fun n => small_tail hp h (g n) (hd n)
  refine ⟨F,fun A s => ?_⟩
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun n _ => hf n s).trans
    ((hsum.summable.sum_le_tsum A (fun n _ => (hd n).le)).trans_eq hsum.tsum_eq)

variable {ι : Type} (key : ι → ℤ) (S : Finset ι)

private theorem upper (v : ℤ → G) (x : G) (T : Finset ℤ) :
    part v (fun k => decide (k ∈ S.image key)) x T ≤ ∑ i ∈ S, ‖⟪v (key i),x⟫_ℂ‖ ^ 2 := by
  simp only [part,decide_eq_true_eq,Finset.sum_ite_mem]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => sq_nonneg _)).trans (Finset.sum_image_le_of_nonneg fun _ _ => sq_nonneg _)

private theorem lower (hv : ∀ k, ‖v k‖ = 1) (x : G) (F : Finset ℤ)
    (h : 25 ≤ ∑ i ∈ S, ‖⟪v (key i),x⟫_ℂ‖ ^ 2)
    (hb : ∀ k ∈ F, ∑ i ∈ S, ‖⟪v (key i),v k⟫_ℂ‖ ^ 2 ≤ C)
    (ht : ∑ i ∈ S, leak v x F (key i) ≤ 1) :
    1 ≤ C * part v (fun k => decide (k ∈ S.image key)) x F := by
  have head (k : ℤ) (hk : k ∈ F) :
      (∑ i ∈ S, if key i = k then ‖⟪v k,x⟫_ℂ‖ ^ 2 else 0) ≤
        C * (if k ∈ S.image key then ‖⟪v k,x⟫_ℂ‖ ^ 2 else 0) := by
    by_cases hm : k ∈ S.image key
    · rw [ite_eq_left hm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb k hk) (sq_nonneg _))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · simp [hi,inner_self_eq_norm_sq_to_K,hv]
      · positivity
    · rw [ite_eq_right hm,mul_zero]
      exact le_of_eq (Finset.sum_eq_zero fun i hi =>
        ite_eq_right fun he => hm (Finset.mem_image.mpr ⟨i,hi,he⟩))
  have hh := Finset.sum_le_sum head
  rw [Finset.sum_comm,← Finset.mul_sum] at hh
  simp only [Finset.sum_ite_eq] at hh
  have he : ∑ i ∈ S, ‖⟪v (key i),x⟫_ℂ‖ ^ 2 =
      (∑ i ∈ S, if key i ∈ F then ‖⟪v (key i),x⟫_ℂ‖ ^ 2 else 0) +
      ∑ i ∈ S, leak v x F (key i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold leak; split <;> simp
  simp only [part,decide_eq_true_eq]
  linarith

theorem finite_tests (hv : ∀ k, ‖v k‖ = 1) (hp : ∀ k, 0 ≤ w k) (h : Weighted v w)
    (g : ℕ → G) (hg : ∀ n, ‖g n‖ = 1) : ∃ F : ℕ → Finset ℤ,
    ∀ (X : Finset G) (A : Finset ℕ), ∃ m : ℤ → Bool,
      (∀ x ∈ X, ∀ T, part v m x T ≤ C * ‖x‖ ^ 2) ∧
      ∀ n ∈ A, 1 ≤ C * part v m (g n) (F n) := by
  classical
  obtain ⟨F,hF⟩ := witnesses hp h g
  refine ⟨F,fun X A => ?_⟩
  let Y := insert (v 0) (X ∪ A.image g ∪ (A.biUnion F).image v)
  let V := Submodule.span ℂ (↑Y : Set G)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ Y.finite_toSet
  have hy {x} (hx : x ∈ Y) : x ∈ V := Submodule.subset_span hx
  let cost (k : ℤ) := ∑ n ∈ A, leak v (g n) (F n) k
  have hn (k : ℤ) : 0 ≤ cost k := Finset.sum_nonneg fun _ _ => leak_nonneg _ _ _ _
  obtain ⟨ι,key,S,hs,hb⟩ := compression hv hp h V (hy (Finset.mem_insert_self _ _)) hn (hF A)
  refine ⟨fun k => decide (k ∈ S.image key),fun x hx T => (upper key S v x T).trans
    (hb x (hy (by simp [Y,hx]))).2,fun n hn' => ?_⟩
  have hgn := (hb (g n) (hy (by simp [Y,Finset.mem_image_of_mem g hn']))).1
  rw [hg,one_pow,mul_one] at hgn
  refine lower key S hv (g n) (F n) hgn (fun k hk => ?_) ?_
  · have hk' : k ∈ A.biUnion F := Finset.mem_biUnion.mpr ⟨n,hn',hk⟩
    have hh := (hb (v k) (hy (by simp [Y,Finset.mem_image_of_mem v hk']))).2
    simpa only [hv,one_pow,mul_one] using hh
  · exact (Finset.sum_le_sum fun i _ => Finset.single_le_sum
      (f := fun j => leak v (g j) (F j) (key i)) (fun _ _ => leak_nonneg _ _ _ _) hn').trans hs

end BernoulliFrames.Sampling
