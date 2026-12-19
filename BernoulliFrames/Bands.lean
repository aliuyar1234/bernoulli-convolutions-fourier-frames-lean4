module

public import BernoulliFrames.Block
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Choose

/-! Choose the next endpoint after the weights. The total weighted
projection error tends to zero by dominated convergence, uniformly
controlling the contribution of all test vectors outside that prefix. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace BernoulliFrames

variable {r : ℝ} {u : ℤ → H} {w : ℤ → ℝ}

theorem energy_sum (hu : ∀ k, ‖u k‖ = 1) (hp : ∀ k, 0 ≤ w k) (hw : Summable w) (f : H) :
    HasSum (fun k => w k * ‖⟪u k,f⟫_ℂ‖ ^ 2) (energy u w f) := by
  apply Summable.hasSum
  apply (hw.mul_right (‖f‖^2)).of_nonneg_of_le (fun k => mul_nonneg (hp k) (sq_nonneg _))
  intro k
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hp k)
  simpa only [hu,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (u k) f

private theorem loss (hu : ∀ k, ‖u k‖ = 1) (hp : ∀ k, 0 ≤ w k) (hw : Summable w)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ f : H,
      energy u w (f - P m f) ≤ ε * ‖f‖ ^ 2 := by
  let R := fun m k => w k * ‖u k - P m (u k)‖ ^ 2
  have hb (m k) : R m k ≤ w k := by
    apply mul_le_of_le_one_right (hp k)
    rw [residual,hu,one_pow]
    exact sub_le_self _ (E_nonneg _ _)
  have hn (m k) : 0 ≤ R m k := mul_nonneg (hp k) (sq_nonneg _)
  have ht : Tendsto (fun m => ∑' k, R m k) atTop (𝓝 0) := by
    have hlim (k) : Tendsto (fun m => R m k) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using
        (((tendsto_const_nhds (x := u k)).sub (P_lim (u k))).norm.pow 2).const_mul (w k)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := R) (g := fun _ => 0) hw hlim (Eventually.of_forall fun m k => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hn m k)]; exact hb m k)
  filter_upwards [ht.eventually (gt_mem_nhds he)] with m hm f
  have hs := hw.of_nonneg_of_le (hn m) (hb m)
  refine (hasSum_le (fun k => ?_) (energy_sum hu hp hw (f - P m f))
    (hs.hasSum.mul_right (‖f‖ ^ 2))).trans (mul_le_mul_of_nonneg_right hm.le (sq_nonneg _))
  change _ ≤ w k * ‖u k - P m (u k)‖ ^ 2 * ‖f‖ ^ 2
  rw [mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hp k)
  have hb' := norm_inner_le_norm (𝕜 := ℂ) (u k - P m (u k)) (f - P m f)
  rw [inner_sub_left,P_perp,sub_zero] at hb'
  apply hb'.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [residual m f, E_nonneg m f,norm_nonneg f]

private theorem split_energy (hu : ∀ k, ‖u k‖ = 1) (hp : ∀ k, 0 ≤ w k) (hw : Summable w)
    (f g : H) : energy u w (f + g) ≤ 2 * (energy u w f + energy u w g) := by
  refine hasSum_le (fun k => ?_) (energy_sum hu hp hw _) (((energy_sum hu hp hw f).add
    (energy_sum hu hp hw g)).mul_left 2)
  rw [inner_add_right,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hp k)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith [sq_nonneg (‖⟪u k,f⟫_ℂ‖ - ‖⟪u k,g⟫_ℂ‖)]

private theorem Good.compressed (hr : Good r) {ε : ℝ} (he : 0 < ε) (l n : ℕ) :
    ∃ (m : ℕ) (w : ℤ → ℝ), n < m ∧ (∀ k, 0 ≤ w k) ∧ Summable w ∧ ∀ f : H,
      (1/2) * (E n f - E (min l n) f) - ε * ‖f‖ ^ 2 ≤ energy hr.tone w f ∧
      energy hr.tone w f ≤ 2 * (E m f - E (min l n) f) + 4 * ε * ‖f‖ ^ 2 := by
  obtain ⟨w,hp,hw,hb⟩ := hr.one_block (min_le_right l n) he
  obtain ⟨m,hm,hf⟩ := ((eventually_gt_atTop n).and (loss hr.tone_unit hp hw he)).exists
  refine ⟨m,w,hm,hp,hw,fun f => ⟨(hb f).1,?_⟩⟩
  have h := split_energy hr.tone_unit hp hw (P m f) (f - P m f)
  rw [add_sub_cancel] at h
  have hp' := (hb (P m f)).2
  rw [norm_P,E_proj ((min_le_right l n).trans hm.le)] at hp'
  linarith [hf f,mul_le_mul_of_nonneg_left (E_le m f) he.le]

def budget (j : ℕ) : ℝ := 1/8 * (1/2)^j

theorem budget_pos (j : ℕ) : 0 < budget j := by unfold budget; positivity

theorem budget_sum : HasSum budget (1/4) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1/8)
  norm_num at h
  exact h

theorem Good.bands (hr : Good r) :
    ∃ (b : ℕ → ℕ) (w : ℕ → ℤ → ℝ), b 0 = 0 ∧ StrictMono b ∧
      (∀ j k, 0 ≤ w j k) ∧ (∀ j, Summable (w j)) ∧ ∀ (j : ℕ) (f : H),
        (1/2) * (E (b (j+1)) f - E (b j) f) - budget j * ‖f‖ ^ 2 ≤ energy hr.tone (w j) f ∧
        energy hr.tone (w j) f ≤ 2 * (E (b (j+2)) f - E (b j) f) + 4 * budget j * ‖f‖ ^ 2 := by
  choose m w hm hp hw hb using fun j => hr.compressed (budget_pos j)
  let b := Nat.twoStepInduction (motive := fun _ => ℕ) 0 1 m
  have hstep (j : ℕ) : b (j+2) = m j (b j) (b (j+1)) := by
    unfold b
    rw [Nat.twoStepInduction]
  have hs : StrictMono b := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    cases j with
    | zero => exact Nat.zero_lt_one
    | succ j => rw [hstep]; exact hm _ _ _
  refine ⟨b,fun j => w j (b j) (b (j+1)),rfl,hs,fun _ => hp _ _ _,fun _ => hw _ _ _,
    fun j f => ?_⟩
  rw [hstep]
  simpa only [min_eq_left (hs (Nat.lt_succ_self j)).le] using hb j (b j) (b (j+1)) f

end BernoulliFrames
