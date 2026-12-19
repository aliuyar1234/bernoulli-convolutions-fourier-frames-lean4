module

public import BernoulliFrames.FiniteTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The masks form a compact space. All inequalities used for the
intersection argument involve only finitely many coordinates. Extend
the lower estimate from the dense sequence using the upper estimate. -/
public section
noncomputable section
open Filter Topology Metric TopologicalSpace
open scoped InnerProductSpace
namespace BernoulliFrames.Sampling

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {v : ℤ → G} {w : ℤ → ℝ} {m : ℤ → Bool}

private theorem part_cont (v : ℤ → G) (x : G) (s : Finset ℤ) :
    Continuous fun m : ℤ → Bool => part v m x s := by
  refine continuous_finsetSum s fun k _ => ?_
  exact (continuous_of_discreteTopology (f := fun b : Bool =>
    if b then ‖⟪v k,x⟫_ℂ‖ ^ 2 else 0)).comp (continuous_apply k)

private theorem all_tests (hv : ∀ k, ‖v k‖ = 1) (hp : ∀ k, 0 ≤ w k) (h : Weighted v w)
    (g : ℕ → G) (hg : ∀ n, ‖g n‖ = 1) : ∃ m : ℤ → Bool,
      (∀ x T, part v m x T ≤ C * ‖x‖ ^ 2) ∧ ∀ n, ∃ T, 1 ≤ C * part v m (g n) T := by
  classical
  obtain ⟨F,hF⟩ := finite_tests hv hp h g hg
  let test (p : Finset G × Finset ℕ) := {m : ℤ → Bool |
    (∀ x ∈ p.1, ∀ T, part v m x T ≤ C * ‖x‖ ^ 2) ∧
    ∀ n ∈ p.2, 1 ≤ C * part v m (g n) (F n)}
  have hc (p) : IsClosed (test p) := by
    simp only [test,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun T =>
      isClosed_le (part_cont v x T) continuous_const).inter
      (isClosed_iInter fun n => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_const.mul (part_cont v (g n) (F n))))
  have hm : Antitone test := by
    intro p q hpq m hm
    exact ⟨fun x hx => hm.1 x (hpq.1 hx), fun n hn => hm.2 n (hpq.2 hn)⟩
  obtain ⟨m,hm'⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    test hm.directed_ge (fun p => hF p.1 p.2) (fun p => (hc p).isCompact) hc
  have hm'' := Set.mem_iInter.mp hm'
  exact ⟨m,fun x => (hm'' ({x},∅)).1 x (Finset.mem_singleton_self x),
    fun n => ⟨_,(hm'' (∅,{n})).2 n (Finset.mem_singleton_self n)⟩⟩

private def total (v : ℤ → G) (m : ℤ → Bool) (x : G) : ℝ :=
  ∑' k, if m k then ‖⟪v k,x⟫_ℂ‖ ^ 2 else 0

private theorem total_sum (hb : ∀ x T, part v m x T ≤ C * ‖x‖ ^ 2) (x : G) :
    HasSum (fun k => if m k then ‖⟪v k,x⟫_ℂ‖ ^ 2 else 0) (total v m x) :=
  (summable_of_sum_le (fun k => by split <;> positivity) (hb x)).hasSum

private theorem close_test (hb : ∀ x T, part v m x T ≤ C * ‖x‖ ^ 2) (x y : G) (T : Finset ℤ) :
    part v m y T ≤ 2 * total v m x + 2 * (C * ‖y-x‖ ^ 2) := by
  have hl : part v m x T ≤ total v m x :=
    ((total_sum hb x).summable.sum_le_tsum T (fun _ _ => by split <;> positivity)).trans_eq
      (total_sum hb x).tsum_eq
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hl zero_le_two)
    (mul_le_mul_of_nonneg_left (hb (y-x) T) zero_le_two))
  simp only [part,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · have hv : ⟪v k,y⟫_ℂ = ⟪v k,x⟫_ℂ + ⟪v k,y-x⟫_ℂ := by rw [← inner_add_right,add_sub_cancel]
    rw [hv]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith [sq_nonneg (‖⟪v k,x⟫_ℂ‖ - ‖⟪v k,y-x⟫_ℂ‖)]
  · simp

private theorem extend_lower (hb : ∀ x T, part v m x T ≤ C * ‖x‖ ^ 2)
    {g : ℕ → sphere (0:G) 1} (hg : DenseRange g)
    (hl : ∀ n, ∃ T, 1 ≤ C * part v m (g n) T) (x : G) :
    1/(2*C) * ‖x‖ ^ 2 ≤ total v m x := by
  by_cases hx : x = 0
  · simp [hx,total]
  let y := (‖x‖ : ℂ)⁻¹ • x
  have hy : y ∈ sphere (0:G) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℂ) hx
  have bound : 1 ≤ C * (2 * total v m y + 2 * (C * ‖y-y‖ ^ 2)) := by
    refine hg.induction_on (p := fun z => 1 ≤ C * (2 * total v m y +
      2 * (C * ‖z.val-y‖ ^ 2))) ⟨y,hy⟩ (isClosed_le continuous_const (by fun_prop)) ?_
    intro n
    obtain ⟨T,hT⟩ := hl n
    exact hT.trans (mul_le_mul_of_nonneg_left (close_test hb y _ T) C_pos.le)
  have he : total v m y = (‖x‖ ^ 2)⁻¹ * total v m x := by
    rw [total,total,← tsum_mul_left]
    exact tsum_congr fun k => by
      simp only [y,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),mul_pow,inv_pow,mul_ite,mul_zero]
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,add_zero,he] at bound
  have hn := norm_pos_iff.mpr hx
  have hC := C_pos
  field_simp at bound ⊢
  linarith

/-- A countable weighted frame of unit vectors with our bounds admits
an unweighted subfamily, indexed by a set rather than a multiset. -/
theorem discretize [SeparableSpace G] (hv : ∀ k, ‖v k‖ = 1) (hp : ∀ k, 0 ≤ w k)
    (h : Weighted v w) : ∃ S : Set ℤ, ∀ x : G,
      Summable (fun k : S => ‖⟪v k,x⟫_ℂ‖ ^ 2) ∧
      1/(2*C) * ‖x‖ ^ 2 ≤ ∑' k : S, ‖⟪v k,x⟫_ℂ‖ ^ 2 ∧
      ∑' k : S, ‖⟪v k,x⟫_ℂ‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  let : Nonempty (sphere (0:G) 1) := ⟨⟨v 0,by simp [hv]⟩⟩
  obtain ⟨g,hg⟩ := exists_dense_seq (sphere (0:G) 1)
  obtain ⟨m,hb,hl⟩ := all_tests hv hp h (fun n => g n) (fun n => by
    simpa only [mem_sphere,dist_zero_right] using (g n).2)
  let S := {k | m k = true}
  refine ⟨S,fun x => ?_⟩
  have ht : HasSum (fun k : S => ‖⟪v k,x⟫_ℂ‖ ^ 2) (total v m x) := by
    apply (hasSum_subtype_iff_indicator (s := S) (f := fun k => ‖⟪v k,x⟫_ℂ‖ ^ 2)).mpr
    exact (total_sum hb x).congr_fun fun k => by simp [Set.indicator,S]
  refine ⟨ht.summable,?_⟩
  rw [ht.tsum_eq]
  exact ⟨extend_lower hb hg hl x,(total_sum hb x).summable.tsum_le_of_sum_le (hb x)⟩

end BernoulliFrames.Sampling
