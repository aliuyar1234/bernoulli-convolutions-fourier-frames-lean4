module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The code starts at exponent 1: bit `i` weighs `r ^ (i+1)`. In `digits`,
index 0 is reserved for a possible integral translate in a resonance.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
namespace BernoulliFrames

abbrev Bits := ℕ → Bool

def bit (b : Bool) : ℤ := if b then 1 else 0

@[fun_prop] theorem continuous_bit : Continuous bit := continuous_of_discreteTopology

def digits (x y : Bits) : ℕ → ℤ
  | 0 => 0
  | i+1 => bit (x i) - bit (y i)

theorem digits_bound (x y : Bits) (i : ℕ) : |(digits x y i : ℝ)| ≤ 1 := by
  cases i with
  | zero => simp [digits]
  | succ i => cases hx : x i <;> cases hy : y i <;> norm_num [digits, hx, hy, bit]

def code (r : ℝ) (x : Bits) := ∑' i : ℕ, (bit (x i) : ℝ) * r ^ (i+1)

def drop (n : ℕ) (x : Bits) : Bits := fun i => x (n+i)

def D (r : ℝ) := r / (1 - r)

structure Small (r : ℝ) : Prop where
  pos : 0 < r
  third : r < 1/3

variable {r : ℝ}

theorem Small.lt_one (hr : Small r) : r < 1 := by linarith [hr.third]

theorem Small.d_pos (hr : Small r) : 0 < D r := div_pos hr.pos (by linarith [hr.lt_one])

theorem Small.d_lt (hr : Small r) : D r < 1/2 := by
  rw [D, div_lt_iff₀ (show 0 < 1 - r by linarith [hr.lt_one])]
  linarith [hr.third]

theorem Small.geo (hr : Small r) : HasSum (fun i : ℕ => r ^ (i+1)) (D r) := by
  simpa [pow_succ, D, div_eq_inv_mul] using
    (hasSum_geometric_of_lt_one hr.pos.le hr.lt_one).mul_right r

theorem bit_mul_bounds {t : ℝ} (ht : 0 ≤ t) (b : Bool) :
    0 ≤ (bit b : ℝ) * t ∧ (bit b : ℝ) * t ≤ t := by
  cases b <;> simp [bit, ht]

theorem Small.summable (hr : Small r) (x : Bits) :
    Summable (fun i : ℕ => (bit (x i) : ℝ) * r ^ (i+1)) := by
  apply hr.geo.summable.of_nonneg_of_le
  · exact fun i => (bit_mul_bounds (pow_nonneg hr.pos.le _) (x i)).1
  · exact fun i => (bit_mul_bounds (pow_nonneg hr.pos.le _) (x i)).2

theorem Small.bounds (hr : Small r) (x : Bits) : code r x ∈ Icc 0 (D r) := by
  refine ⟨tsum_nonneg fun i => (bit_mul_bounds (pow_nonneg hr.pos.le _) (x i)).1, ?_⟩
  exact hasSum_le (fun i => (bit_mul_bounds (pow_nonneg hr.pos.le _) (x i)).2)
    (hr.summable x).hasSum hr.geo

theorem Small.diff (hr : Small r) (x y : Bits) : |code r x - code r y| ≤ D r := by
  rw [abs_le]
  constructor <;> linarith [(hr.bounds x).1, (hr.bounds x).2, (hr.bounds y).1, (hr.bounds y).2]

theorem Small.split (hr : Small r) (n : ℕ) (x y : Bits) :
    code r x - code r y =
    ∑ i ∈ Finset.range n, (digits x y (i+1) : ℝ) * r ^ (i+1) +
    r ^ n * (code r (drop n x) - code r (drop n y)) := by
  have aux (z : Bits) : code r z =
      ∑ i ∈ Finset.range n, (bit (z i) : ℝ) * r ^ (i+1) + r^n * code r (drop n z) := by
    rw [code, ← (hr.summable z).sum_add_tsum_nat_add n, code, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro i
    simp only [drop, add_assoc, pow_add]
    ac_rfl
  rw [aux x, aux y, add_sub_add_comm, ← Finset.sum_sub_distrib,
    ← mul_sub]
  simp [digits, sub_mul]

theorem Small.unique (hr : Small r) {x y x' y' : Bits}
    (he : code r x - code r y = code r x' - code r y') : digits x y = digits x' y' := by
  funext j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rfl
    | succ n =>
      have heq : ∑ i ∈ Finset.range n, (digits x y (i+1) : ℝ) * r^(i+1) =
          ∑ i ∈ Finset.range n, (digits x' y' (i+1) : ℝ) * r^(i+1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih (i+1) (Nat.succ_lt_succ (Finset.mem_range.mp hi))]
      rw [hr.split (n+1) x y, hr.split (n+1) x' y', Finset.sum_range_succ,
        Finset.sum_range_succ, heq, add_assoc, add_assoc, add_right_inj,
        mul_comm (digits x y (n+1) : ℝ), mul_comm (digits x' y' (n+1) : ℝ),
        ← mul_add, ← mul_add] at he
      have hc := mul_left_cancel₀ (pow_ne_zero (n+1) hr.pos.ne') he
      have lt (u v : Bits) : |code r (drop (n+1) u) - code r (drop (n+1) v)| < 1/2 :=
        (hr.diff _ _).trans_lt hr.d_lt
      apply le_antisymm <;> apply Int.lt_add_one_iff.mp <;>
        rw [← Int.cast_lt (R := ℝ)] <;> push_cast <;>
        linarith [(abs_lt.mp (lt x y)).1, (abs_lt.mp (lt x y)).2,
          (abs_lt.mp (lt x' y')).1, (abs_lt.mp (lt x' y')).2]

theorem Small.continuous (hr : Small r) : Continuous (code r) := by
  apply continuous_tsum (u := fun i : ℕ => r^(i+1)) _ hr.geo.summable
  · intro i x
    have h := bit_mul_bounds (pow_nonneg hr.pos.le (i+1)) (x i)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  · intro i
    fun_prop

end BernoulliFrames
