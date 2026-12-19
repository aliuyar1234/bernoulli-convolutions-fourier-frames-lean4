module

public import BernoulliFrames.Packets

/-! The box overlap is exactly one on the diagonal. Off the diagonal
the missing mass costs at most ε times the grid *outside* the block. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace BernoulliFrames

variable {r : ℝ} {J : Finset ℕ} {L : ℕ}

def actual (r : ℝ) (L : ℕ) (A : Finset (Lattice J)) : Kernel := fun x y =>
  (↑(if (off L J).restrict x = (off L J).restrict y then
    (2:ℝ)^L * matrix A x y * tail r L x y else 0) : ℂ)

private theorem prefix_eq (hs : J ⊆ Finset.range L) (x y : Bits) :
    (Finset.range L).restrict x = (Finset.range L).restrict y ↔
      (off L J).restrict x = (off L J).restrict y ∧ J.restrict x = J.restrict y := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h ⟨i,(Finset.mem_sdiff.mp i.2).1⟩,
      funext fun i => congrFun h ⟨i,hs i.2⟩⟩
  · rintro ⟨ho,hj⟩
    funext i
    by_cases h : i.val ∈ J
    · exact congrFun hj ⟨i,h⟩
    · exact congrFun ho ⟨i,Finset.mem_sdiff.mpr ⟨i.2,h⟩⟩

private theorem scale (hs : J ⊆ Finset.range L) :
    (2:ℝ)^L * (Fintype.card (Cube J) : ℝ)⁻¹ = 2^(off L J).card := by
  have hc : (off L J).card + J.card = L := by
    simpa only [off,Finset.card_range] using Finset.card_sdiff_add_card_eq_card hs
  simp only [Cube,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,← div_eq_mul_inv]
  rw [div_eq_iff (by positivity),← pow_add,hc]

theorem Small.compare (hr : Small r) (hs : J ⊆ Finset.range L) {ε : ℝ} (he : 0 < ε)
    {A : Finset (Lattice J)} (ha : 0 < A.card)
    (hc : ∀ d : Lattice J, (∀ j, -1 ≤ d j ∧ d j ≤ 1) →
      (1-ε) * (A.card : ℝ) ≤ (inside A d).card) (x y : Bits) :
    ‖actual r L A x y - ideal r L J x y‖ ≤ ε * grid (off L J) x y := by
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast ha
  rw [actual,ideal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  by_cases ho : (off L J).restrict x = (off L J).restrict y
  · by_cases hj : J.restrict x = J.restrict y
    · have hd : delta J x y = 0 := by
        funext i
        have hi : x i = y i := congrFun hj i
        simp [delta,digits,hi]
      have hi : inside A (delta J x y) = A := by simp [hd,inside]
      simp only [grid,prefix_eq hs,ho,hj,and_self,↓reduceIte,Finset.card_range,
        matrix,hi,div_self hA.ne',one_mul,center,mul_sub,mul_one,scale hs,sub_self,abs_zero]
      positivity
    · let c := ((inside A (delta J x y)).card : ℝ) / A.card
      have hlo : 1-ε ≤ c := (le_div_iff₀ hA).mpr (hc _ (delta_small J x y))
      have hhi : c ≤ 1 := (div_le_one hA).mpr
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
      have ht : 0 ≤ tail r L x y ∧ tail r L x y ≤ 1 := by
        unfold tail
        constructor <;> linarith [hr.diff (drop L x) (drop L y),hr.d_lt,
          abs_nonneg (code r (drop L x) - code r (drop L y))]
      have hm : 2^L * matrix A x y = -c * 2^(off L J).card := by
        unfold matrix center
        rw [ite_eq_right hj,← scale hs]
        unfold c
        ring
      simp only [grid,prefix_eq hs,ho,hj,and_false,↓reduceIte,hm]
      rw [show -c * 2^(off L J).card * tail r L x y -
          (0 - 2^(off L J).card) * tail r L x y =
          (1-c) * tail r L x y * 2^(off L J).card by ring,
        abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hhi) ht.1) (by positivity))]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (sub_nonneg.mpr hhi) ht.2).trans (by linarith)) (by positivity)
  · simp [grid,prefix_eq hs,ho]

def Small.tone (hr : Small r) (k : ℤ) : H := vec (hr.wave 0 k)

@[simp] theorem Small.tone_unit (hr : Small r) (k : ℤ) : ‖hr.tone k‖ = 1 :=
  vec_unit (hr.wave_norm 0 k)

def energy (u : ℤ → H) (w : ℤ → ℝ) (f : H) := ∑' k, w k * ‖⟪u k,f⟫_ℂ‖ ^ 2

theorem Good.one_block (hr : Good r) {l n : ℕ} (h : l ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℤ → ℝ, (∀ k, 0 ≤ w k) ∧ Summable w ∧ ∀ f : H,
      (1/2) * (E n f - E l f) - ε * ‖f‖ ^ 2 ≤ energy hr.tone w f ∧
      energy hr.tone w f ≤ ‖f‖ ^ 2 - E l f + ε * ‖f‖ ^ 2 := by
  let J := Finset.Ico l n
  have hj : J ⊆ Finset.range n := fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  obtain ⟨A,ha,hc⟩ := exists_box J he
  obtain ⟨L,hL,hk⟩ := ((eventually_ge_atTop n).and (hr.block_kernel hj A)).exists
  have hp := weight_pos hr.toSmall n L A
  obtain ⟨hw,hs,heq⟩ := gram_series hp (hr.wave_norm 0) (K := actual r L A)
    (fun x y => by simp_rw [Small.gram_wave]; exact hk x y)
  obtain ⟨hi,hb⟩ := hr.ideal_bounds h hL
  refine ⟨_,hp,hw,fun f => ?_⟩
  have hdiff := abs_le.mp (form_cmp hs hi he.le
    (hr.compare (hj.trans (Finset.range_mono hL)) he ha hc) f)
  have heq' : energy hr.tone (weight r n L A) f = form (actual r L A) f := (heq f).tsum_eq
  rw [heq']
  constructor <;> linarith [(hb f).1,(hb f).2,hdiff.1,hdiff.2]

end BernoulliFrames
