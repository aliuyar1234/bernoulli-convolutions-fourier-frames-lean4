module

public import PaperLib.Analysis.Matrix.KadisonSingerPartition
import Mathlib.Tactic.Linarith

/-! Finite-dimensional selection, with a cost. The cost will be the
combined leakage of finitely many lower-frame tests. -/
public section
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
namespace BernoulliFrames.Sampling

@[expose] def C : ℝ := 345600
theorem C_pos : 0 < C := by norm_num [C]

variable {d ι : Type} [Fintype d]

private theorem order_test {A B : Matrix d d ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    A ≤ B ↔ ∀ x : EuclideanSpace ℂ d,
      star x.ofLp ⬝ᵥ A *ᵥ x.ofLp ≤ star x.ofLp ⬝ᵥ B *ᵥ x.ofLp := by
  rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec,and_iff_right (hb.sub ha)]
  simp only [sub_mulVec,dotProduct_sub,sub_nonneg]
  exact ⟨fun h x => h x.ofLp,fun h x => h (WithLp.toLp 2 x)⟩

private theorem dot_inner (x y : EuclideanSpace ℂ d) :
    star x.ofLp ⬝ᵥ y.ofLp = ⟪x,y⟫_ℂ := dotProduct_comm _ _

private theorem identity_test [DecidableEq d] (a : ℝ) (x : EuclideanSpace ℂ d) :
    star x.ofLp ⬝ᵥ (a • (1 : Matrix d d ℂ)) *ᵥ x.ofLp = (↑(a * ‖x‖ ^ 2) : ℂ) := by
  rw [smul_mulVec,one_mulVec,dotProduct_smul,dot_inner,inner_self_eq_norm_sq_to_K,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  rfl

private def frameOp (v : ι → EuclideanSpace ℂ d) (s : Finset ι) :=
  ∑ i ∈ s, vecMulVec (v i).ofLp (star (v i).ofLp)

private theorem frame_test (v : ι → EuclideanSpace ℂ d) (s : Finset ι) (x : EuclideanSpace ℂ d) :
    star x.ofLp ⬝ᵥ frameOp v s *ᵥ x.ofLp = (↑(∑ i ∈ s, ‖⟪v i,x⟫_ℂ‖ ^ 2) : ℂ) := by
  rw [frameOp,sum_mulVec,dotProduct_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecMulVec_mulVec,dotProduct_smul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,
    dot_inner,dot_inner,← inner_conj_symm,← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]

variable [DecidableEq d]

private theorem frame_bounds (v : ι → EuclideanSpace ℂ d) (s : Finset ι) (a b : ℝ) :
    (a • (1 : Matrix d d ℂ) ≤ frameOp v s ∧ frameOp v s ≤ b • (1 : Matrix d d ℂ)) ↔
      ∀ x, a * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖⟪v i,x⟫_ℂ‖ ^ 2 ∧
        ∑ i ∈ s, ‖⟪v i,x⟫_ℂ‖ ^ 2 ≤ b * ‖x‖ ^ 2 := by
  have hf : (frameOp v s).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg (fun i _ => Matrix.nonneg_iff_posSemidef.mpr
      (posSemidef_vecMulVec_self_star (v i).ofLp)))).isHermitian
  have hi (t : ℝ) : (t • (1 : Matrix d d ℂ)).IsHermitian := isHermitian_one.smul rfl
  rw [order_test (hi a) hf,order_test hf (hi b),← forall_and]
  simp only [identity_test,frame_test,Complex.le_def,Complex.ofReal_re,Complex.ofReal_im,and_true]

variable [Fintype ι] [DecidableEq ι]

private theorem partition [Nonempty d] (v : ι → EuclideanSpace ℂ d) (a : ℝ) (ha : 100 < a)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hb : ∀ x, a * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪v i,x⟫_ℂ‖ ^ 2 ∧
      ∑ i, ‖⟪v i,x⟫_ℂ‖ ^ 2 ≤ 96 * a * ‖x‖ ^ 2) :
    ∃ (t : ℕ) (J : Fin t → Finset ι), (∀ F : ι → ℝ, ∑ j, ∑ i ∈ J j, F i = ∑ i, F i) ∧
      ∀ j x, 25 * ‖x‖ ^ 2 ≤ ∑ i ∈ J j, ‖⟪v i,x⟫_ℂ‖ ^ 2 ∧
        ∑ i ∈ J j, ‖⟪v i,x⟫_ℂ‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨hl,hu⟩ := (frame_bounds v Finset.univ a (96*a)).mpr hb
  obtain ⟨t,J,hd,hj,hb'⟩ := kadisonSinger_iterated_partition v a (96*a) 1 zero_lt_one
    (by linarith) hl hu (fun i => pow_le_one₀ (norm_nonneg _) (hv i))
  refine ⟨t,J,fun F => ?_,fun j => (frame_bounds v (J j) 25 C).mp ?_⟩
  · have h : (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint J :=
      fun _ _ _ _ hij => hd hij
    rw [← Finset.sum_biUnion h,hj]
  · have he : 3600 * (96*a/a) * 1 = C := by
      rw [mul_div_cancel_right₀ _ (by linarith : a ≠ 0)]
      norm_num [C]
    simpa only [he,mul_one,frameOp,C] using hb' j

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem select (v : ι → G) (a : ℝ) (ha : 100 < a) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hb : ∀ x, a * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪v i,x⟫_ℂ‖ ^ 2 ∧
      ∑ i, ‖⟪v i,x⟫_ℂ‖ ^ 2 ≤ 96 * a * ‖x‖ ^ 2)
    (x₀ : G) (hx : ‖x₀‖ = 1) (cost : ι → ℝ) (hc : 2*C * ∑ i, cost i ≤ a) :
    ∃ S : Finset ι, (∑ i ∈ S, cost i ≤ 1) ∧ ∀ x, 25 * ‖x‖ ^ 2 ≤ ∑ i ∈ S, ‖⟪v i,x⟫_ℂ‖ ^ 2 ∧
      ∑ i ∈ S, ‖⟪v i,x⟫_ℂ‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  let : Nontrivial G := ⟨x₀,0,fun he => by simp [he] at hx⟩
  let : Nonempty (Fin (Module.finrank ℂ G)) := ⟨⟨0,Module.finrank_pos⟩⟩
  let e := (stdOrthonormalBasis ℂ G).repr
  obtain ⟨t,J,hs,h⟩ := partition (fun i => e (v i)) a ha (by simpa using hv) (by
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa only [e.norm_map,e.inner_map_map] using hb x)
  have hb' (j) (x : G) : 25 * ‖x‖ ^ 2 ≤ ∑ i ∈ J j, ‖⟪v i,x⟫_ℂ‖ ^ 2 ∧
      ∑ i ∈ J j, ‖⟪v i,x⟫_ℂ‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
    simpa only [e.norm_map,e.inner_map_map] using h j (e x)
  suffices ∃ j, ∑ i ∈ J j, cost i ≤ 1 by
    obtain ⟨j,hj⟩ := this
    exact ⟨_,hj,hb' j⟩
  by_contra! hn
  have bound : ∑ i, ‖⟪v i,x₀⟫_ℂ‖ ^ 2 ≤ C * ∑ i, cost i := by
    rw [← hs (fun i => ‖⟪v i,x₀⟫_ℂ‖ ^ 2),← hs cost,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (hb' j x₀).2.trans ?_
    rw [hx,one_pow]
    exact mul_le_mul_of_nonneg_left (hn j).le C_pos.le
  have hlo := (hb x₀).1
  rw [hx,one_pow] at hlo
  linarith

end BernoulliFrames.Sampling
