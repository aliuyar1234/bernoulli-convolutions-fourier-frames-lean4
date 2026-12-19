module

public import BernoulliFrames.Box
public import BernoulliFrames.Tent

/-!
The half-grid Fejér filter in sum-of-squares form. Group the box modes
by their parity vector. Removing the constant component on the parity
classes is precisely deleting the zero translate of the product kernel.
-/
@[expose] public section
noncomputable section
open Filter
open scoped ComplexConjugate
namespace BernoulliFrames

variable {J : Finset ℕ}

def center {α : Type} [DecidableEq α] [Fintype α] (a b : α) : ℝ :=
  (if a = b then 1 else 0) - (Fintype.card α : ℝ)⁻¹

theorem center_sq {α : Type} [DecidableEq α] [Fintype α] (a b : α) :
    ∑ u, center a u * center b u = center a b := by
  have : Nonempty α := ⟨a⟩
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [center, sub_mul, mul_sub, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
    mul_one, Finset.sum_sub_distrib]
  simp [h]

def extend (a : Lattice J) : ℕ → ℤ := fun i => if hi : i ∈ J then a ⟨i,hi⟩ else 0

def phase (r : ℝ) (n : ℕ) (a : Lattice J) := value r n (extend a)

theorem phase_sub (r : ℝ) (n : ℕ) (a b : Lattice J) :
    phase r n (a-b) = phase r n a - phase r n b := by
  unfold phase value
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J <;> simp [extend,hi, sub_mul]

def window (r : ℝ) (n : ℕ) (A : Finset (Lattice J)) (k : ℤ) : ℝ :=
  ∑ u : Cube J, ‖∑ a ∈ A, (center (color a) u : ℂ) * χ k (phase r n a)‖ ^ 2

theorem window_modes (r : ℝ) (n : ℕ) (A : Finset (Lattice J)) (k : ℤ) :
    (window r n A k : ℂ) = ∑ a ∈ A, ∑ b ∈ A,
      (center (color a) (color b) : ℂ) * conj (χ k (phase r n (a-b))) := by
  unfold window
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← center_sq,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [phase_sub,χ_sub,map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,
    Complex.ofReal_mul]
  ring

def weight (r : ℝ) (n L : ℕ) (A : Finset (Lattice J)) (k : ℤ) : ℝ :=
  2^L / (A.card : ℝ) * tentWeight (r^L/2) k * window r n A k

theorem weight_pos {r : ℝ} (hr : Small r) (n L : ℕ) (A : Finset (Lattice J)) (k : ℤ) :
    0 ≤ weight r n L A k := by
  exact mul_nonneg (mul_nonneg (by positivity) (tentWeight_pos (half_pos (pow_pos hr.pos _)) _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem weight_modes {r : ℝ} (hr : Small r) (n L : ℕ) (A : Finset (Lattice J)) (t : ℝ) :
    HasSum (fun k => (weight r n L A k : ℂ) * χ k t)
      (↑((2:ℝ)^L / A.card * ∑ a ∈ A, ∑ b ∈ A, center (color a) (color b) *
        tent (r^L/2) (t - phase r n (a-b))) : ℂ) := by
  have hp := half_pos (pow_pos hr.pos L)
  have hb : r^L/2 ≤ 1/2 := by linarith [pow_le_one₀ hr.pos.le hr.lt_one.le (n := L)]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  have H := (hasSum_sum (s := A) fun a _ => hasSum_sum (s := A) fun b _ =>
    (tent_series hp hb (t - phase r n (a-b))).mul_left (center (color a) (color b) : ℂ))
      |>.mul_left (↑((2:ℝ)^L/A.card) : ℂ)
  refine H.congr_fun fun k => ?_
  rw [weight,Complex.ofReal_mul,Complex.ofReal_mul,window_modes]
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [χ_sub]
  ring

def off (L : ℕ) (J : Finset ℕ) := Finset.range L \ J

theorem matches_extend {x y : Bits} {L : ℕ} (hs : J ⊆ Finset.range L) (a : Lattice J) :
    Matches x y (extend a) L ↔
      (off L J).restrict x = (off L J).restrict y ∧ a = delta J x y := by
  have hz (i : ℕ) : digits x y (i+1) = 0 ↔ x i = y i := by
    cases hx : x i <;> cases hy : y i <;> simp [digits,bit,hx,hy]
  constructor
  · intro h
    constructor
    · funext i
      obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp i.2
      apply (hz _).mp
      rw [h i (Finset.mem_range.mp hi)]
      simp [extend,hj]
    · funext i
      simpa [delta,extend,i.2] using (h i (Finset.mem_range.mp (hs i.2))).symm
  · rintro ⟨ho,rfl⟩ i hi
    by_cases hj : i ∈ J
    · simp [extend,hj,delta]
    · rw [extend,dite_eq_right hj,hz]
      exact congrFun ho ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi,hj⟩⟩

def matrix (A : Finset (Lattice J)) (x y : Bits) : ℝ :=
  ((inside A (delta J x y)).card : ℝ) / A.card * center (J.restrict x) (J.restrict y)

theorem Good.block_kernel {r : ℝ} (hr : Good r) {n : ℕ} (hn : J ⊆ Finset.range n)
    (A : Finset (Lattice J)) : ∀ᶠ L : ℕ in atTop, ∀ x y,
    HasSum (fun k => (weight r n L A k : ℂ) * χ k (code r x - code r y))
      (↑(if (off L J).restrict x = (off L J).restrict y then
        (2:ℝ)^L * matrix A x y * tail r L x y else 0) : ℂ) := by
  have hc : ∀ᶠ L : ℕ in atTop, ∀ a ∈ A, ∀ b ∈ A, ∀ x y,
      tent (r^L/2) (code r x - code r y - phase r n (a-b)) =
      if Matches x y (extend (a-b)) L then tail r L x y else 0 := by
    refine (eventually_all_finset A).mpr fun a _ => (eventually_all_finset A).mpr fun b _ =>
      hr.cutoff (n := n) (m := extend (a-b)) fun i hi => ?_
    have hi' : i ∉ J := fun h => Nat.not_lt_of_ge hi (Finset.mem_range.mp (hn h))
    simp [extend,hi']
  filter_upwards [hc,eventually_ge_atTop n] with L hL hnL x y
  convert weight_modes hr.toSmall n L A (code r x - code r y) using 2
  have hsub := hn.trans (Finset.range_mono hnL)
  have hterm (a : Lattice J) (ha : a ∈ A) (b : Lattice J) (hb : b ∈ A) :
      center (color a) (color b) * tent (r^L/2) (code r x - code r y - phase r n (a-b)) =
      if b = a - delta J x y then
        (if (off L J).restrict x = (off L J).restrict y then
          center (J.restrict x) (J.restrict y) * tail r L x y else 0) else 0 := by
    rw [hL a ha b hb x y,if_congr (matches_extend hsub (a-b)) rfl rfl]
    by_cases he : a-b = delta J x y
    · have hcol := color_eq he
      rw [ite_eq_left (by rw [← he]; abel : b = a - delta J x y)]
      simp [he,center,hcol]
    · have hne : b ≠ a - delta J x y := by intro h; apply he; rw [h]; abel
      simp [he,hne]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (hterm a ha)]
  simp only [Finset.sum_ite_eq']
  rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
  unfold matrix inside
  split_ifs <;> ring

end BernoulliFrames
