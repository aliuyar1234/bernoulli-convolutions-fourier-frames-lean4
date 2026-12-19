module

public import BernoulliFrames.Separation
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
Filter modes can be much larger than digits. First separate the mismatches
inside the filter; only then choose how far to read the remaining zeroes.
-/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace BernoulliFrames

abbrev Torus := AddCircle (1 : ℝ)

def tent (h t : ℝ) : ℝ := max (1 - ‖(t : Torus)‖ / h) 0

def value (r : ℝ) (n : ℕ) (m : ℕ → ℤ) :=
  ∑ i ∈ Finset.range n, (m i : ℝ) * r^(i+1)

def Matches (x y : Bits) (m : ℕ → ℤ) (n : ℕ) :=
  ∀ i < n, digits x y (i+1) = m i

instance (x y : Bits) (m : ℕ → ℤ) (n : ℕ) : Decidable (Matches x y m n) :=
  Nat.decidableBallLT _ _

def tail (r : ℝ) (L : ℕ) (x y : Bits) := 1 - 2 * |code r (drop L x) - code r (drop L y)|

variable {r : ℝ} {n L : ℕ} {m : ℕ → ℤ} {x y : Bits}

theorem Good.recover (hr : Good r) (k : ℤ)
    (he : code r x - code r y - value r n m = k) : k = 0 ∧ Matches x y m n := by
  let f : ℕ → ℤ := fun a => Nat.casesOn a k (fun i => if i < n then m i else 0)
  have hf : ∀ a, f a ≠ 0 → a ∈ Finset.range (n+1) := by
    rintro (_|i) hi
    · simp
    · simpa using (show i < n by by_contra h; simp [f,h] at hi)
  let p := Finsupp.onFinset (Finset.range (n+1)) f hf
  have hp : (series p).sum r = code r x - code r y := by
    rw [series_eq, tsum_eq_sum (s := Finset.range (n+1))]
    · rw [Finset.sum_range_succ']
      have hsum : ∑ i ∈ Finset.range n, (p (i+1) : ℝ) * r^(i+1) = value r n m := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [p,f,Finset.mem_range.mp hi]
      rw [hsum]
      rw [show p 0 = k from rfl, pow_zero, mul_one]
      linarith
    · intro i hi
      simp [p,not_not.mp (mt (hf i) hi)]
  have hm := hr.uniqueMode p x y hp
  constructor
  · simpa [p,f,digits] using congrFun hm 0
  · intro i hi
    simpa [p,f,hi] using (congrFun hm (i+1)).symm

theorem Good.not_reciprocal (hr : Good r) (q : ℕ) : r ≠ 1 / (q : ℝ) := by
  intro he
  have hq : (q : ℝ) ≠ 0 := by
    intro h
    rw [h, div_zero] at he
    exact hr.pos.ne' he
  have hm := hr.recover (x := fun _ => false) (y := fun _ => false) (n := 1)
    (m := fun _ => -(q : ℤ)) 1 (by simp [value,he,hq])
  exact one_ne_zero hm.1

private theorem mismatch_closed (n : ℕ) (m : ℕ → ℤ) :
    IsClosed {z : Bits × Bits | ¬ Matches z.1 z.2 m n} := by
  let f : Bits × Bits → (Fin n → ℤ) := fun z i => digits z.1 z.2 (i+1)
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    simp only [f,digits]
    fun_prop
  have ht : {z : Bits × Bits | ¬ Matches z.1 z.2 m n} =
      (f ⁻¹' {fun i : Fin n => m i})ᶜ := by
    ext z
    simp [Matches, f, funext_iff, Fin.forall_iff]
  rw [ht]
  exact ((isOpen_discrete _).preimage hc).isClosed_compl

private theorem Good.first_gap (hr : Good r) (n : ℕ) (m : ℕ → ℤ) :
    ∀ᶠ L : ℕ in atTop, ∀ x y, ‖(↑(code r x - code r y - value r n m) : Torus)‖ < r^L/2 →
      Matches x y m n := by
  let s := {z : Bits × Bits | ¬ Matches z.1 z.2 m n}
  let g : Bits × Bits → ℝ := fun z => ‖(↑(code r z.1 - code r z.2 - value r n m) : Torus)‖
  have hg : Continuous g := ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (((hr.continuous.comp continuous_fst).sub (hr.continuous.comp continuous_snd)).sub
      continuous_const)).norm
  by_cases hs : s.Nonempty
  · obtain ⟨z,hz,hle⟩ := (mismatch_closed n m).isCompact.exists_isMinOn hs hg.continuousOn
    have hpos : 0 < g z := by
      apply norm_pos_iff.mpr
      intro h
      obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
      rw [zsmul_eq_mul, mul_one] at hk
      exact hz (hr.recover k hk.symm).2
    have ht : Tendsto (fun L : ℕ => r^L/2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.pos.le hr.lt_one).div_const 2
    filter_upwards [ht.eventually (gt_mem_nhds hpos)] with L hL x y hxy
    by_contra h
    exact (hle (show (x,y) ∈ s from h)).not_gt (hxy.trans hL)
  · exact Eventually.of_forall fun _ x y _ => by by_contra h; exact hs ⟨(x,y),h⟩

private theorem Small.remainder (hr : Small r) (hm : ∀ i ≥ n, m i = 0) (h : n ≤ L)
    (he : Matches x y m L) :
    ‖(↑(code r x - code r y - value r n m) : Torus)‖ =
      r^L * |code r (drop L x) - code r (drop L y)| := by
  have hs : ∑ i ∈ Finset.range L, (digits x y (i+1) : ℝ) * r^(i+1) = value r n m := by
    rw [value, Finset.sum_subset (Finset.range_mono h) (f := fun i => (m i : ℝ) * r^(i+1))]
    · exact Finset.sum_congr rfl fun i hi => by rw [he i (Finset.mem_range.mp hi)]
    · intro i _ hi
      simp [hm i (le_of_not_gt (mt Finset.mem_range.mpr hi))]
  rw [hr.split L, hs, add_sub_cancel_left, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr,
    abs_mul, abs_of_pos (pow_pos hr.pos _)]
  rw [abs_mul, abs_of_pos (pow_pos hr.pos _), abs_one]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr.pos.le hr.lt_one.le)).trans
    ((hr.diff _ _).trans hr.d_lt.le)

private theorem Small.next (hr : Small r) {L : ℕ}
    (h : |code r (drop L x) - code r (drop L y)| < r/2) : digits x y (L+1) = 0 := by
  rw [hr.split 1, Finset.sum_range_one, zero_add, pow_one] at h
  have hd : digits (drop L x) (drop L y) 1 = digits x y (L+1) := by simp [drop,digits]
  rw [hd, mul_comm (digits x y (L+1) : ℝ), ← mul_add, abs_mul, abs_of_pos hr.pos,
    div_eq_mul_one_div, mul_lt_mul_iff_right₀ hr.pos] at h
  have hr' := (hr.diff (drop 1 (drop L x)) (drop 1 (drop L y))).trans_lt hr.d_lt
  have hlt : |(digits x y (L+1) : ℝ)| < 1 := by
    rw [abs_lt] at h hr' ⊢
    constructor <;> linarith
  have hi : |digits x y (L+1)| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at hi
  omega

theorem Good.cutoff (hr : Good r) (hm : ∀ i ≥ n, m i = 0) :
    ∀ᶠ L : ℕ in atTop, ∀ x y,
      tent (r^L/2) (code r x - code r y - value r n m) =
      if Matches x y m L then tail r L x y else 0 := by
  filter_upwards [hr.first_gap n m, eventually_ge_atTop n] with L hg hL x y
  have hpos := pow_pos hr.pos L
  unfold tent
  split_ifs with he
  · have hdiv (z : ℝ) : r^L * z / (r^L/2) = 2 * z := by field_simp
    rw [hr.remainder hm hL he, hdiv]
    exact max_eq_left (by linarith [hr.diff (drop L x) (drop L y),hr.d_lt])
  · apply max_eq_right
    rw [sub_nonpos, le_div_iff₀ (half_pos hpos), one_mul]
    by_contra! h
    apply he
    suffices ∀ j, n ≤ j → j ≤ L → Matches x y m j from this L hL le_rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => hg x y h
    | succ j hj ih =>
      intro hjL
      have hi := ih (by omega)
      intro i hji
      by_cases hlt : i < j
      · exact hi i hlt
      have hij : i = j := by omega
      subst i
      rw [hm j hj]
      apply hr.next
      rw [hr.remainder hm hj hi] at h
      have hpow := pow_le_pow_of_le_one hr.pos.le hr.lt_one.le hjL
      rw [pow_succ] at hpow
      apply (mul_lt_mul_iff_right₀ (pow_pos hr.pos j)).mp
      rw [← mul_div_assoc]
      linarith

end BernoulliFrames
