module

public import BernoulliFrames.Bands

/-! Summing the adaptive blocks. The lower bands telescope once;
the upper bands telescope twice. Frequency zero supplies the constants. -/
public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace BernoulliFrames

variable {r : ℝ}

private theorem telescope {b : ℕ → ℕ} (hb : StrictMono b) (f : H) :
    HasSum (fun j => E (b (j+1)) f - E (b j) f) (‖f‖ ^ 2 - E (b 0) f) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => sub_nonneg.mpr
    (E_mono f (hb (Nat.lt_succ_self j)).le))]
  simp_rw [Finset.sum_range_sub (fun i => E (b i) f)]
  exact ((E_lim f).comp hb.tendsto_atTop).sub_const _

private theorem twice {b : ℕ → ℕ} (hb : StrictMono b) (f : H) :
    HasSum (fun j => E (b (j+2)) f - E (b j) f)
      ((‖f‖ ^ 2 - E (b 0) f) + (‖f‖ ^ 2 - E (b 1) f)) := by
  have h : StrictMono (fun j => b (j+1)) := fun _ _ h => hb (Nat.succ_lt_succ h)
  exact ((telescope hb f).add (telescope h f)).congr_fun fun i => by ring

private theorem collect {u : ℤ → H} (hu : ∀ k, ‖u k‖ = 1)
    {w : ℕ → ℤ → ℝ} (hp : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Summable (w j)) (f : H)
    (hs : Summable fun j => energy u (w j) f) :
    HasSum (fun k => ((if k = 0 then 1 else 0) + ∑' j, w j k) * ‖⟪u k,f⟫_ℂ‖ ^ 2)
      (‖⟪u 0,f⟫_ℂ‖ ^ 2 + ∑' j, energy u (w j) f) := by
  let a := fun j k => w j k * ‖⟪u k,f⟫_ℂ‖ ^ 2
  have h : Summable (Function.uncurry a) :=
    (summable_prod_of_nonneg (fun p => mul_nonneg (hp p.1 p.2) (sq_nonneg _))).mpr
      ⟨fun j => (energy_sum hu (hp j) (hw j) f).summable,hs⟩
  have hc : HasSum (fun k => ∑' j, a j k) (∑' j, energy u (w j) f) := by
    rw [show (∑' j, energy u (w j) f) = ∑' k, ∑' j, a j k from h.tsum_comm.symm]
    exact h.prod_symm.prod.hasSum
  refine ((hasSum_ite_eq (0:ℤ) (‖⟪u 0,f⟫_ℂ‖ ^ 2)).add hc).congr_fun fun k => ?_
  by_cases hk : k = 0 <;> simp [hk,a,add_mul,tsum_mul_right]

theorem Good.weighted (hr : Good r) : ∃ w : ℤ → ℝ, (∀ k, 0 ≤ w k) ∧ ∀ f : H,
    Summable (fun k => w k * ‖⟪hr.tone k,f⟫_ℂ‖ ^ 2) ∧
    (1/4) * ‖f‖ ^ 2 ≤ energy hr.tone w f ∧ energy hr.tone w f ≤ 6 * ‖f‖ ^ 2 := by
  obtain ⟨b,w,h0,hb,hp,hw,h⟩ := hr.bands
  refine ⟨fun k => (if k = 0 then 1 else 0) + ∑' j, w j k,
    fun k => add_nonneg (by split <;> norm_num) (tsum_nonneg fun j => hp j k),fun f => ?_⟩
  have hl := ((telescope hb f).mul_left (1/2)).sub (budget_sum.mul_right (‖f‖ ^ 2))
  have hu := ((twice hb f).mul_left 2).add ((budget_sum.mul_left 4).mul_right (‖f‖ ^ 2))
  have hs : Summable (fun j => energy hr.tone (w j) f) :=
    hu.summable.of_nonneg_of_le (fun j => tsum_nonneg fun k =>
      mul_nonneg (hp j k) (sq_nonneg _)) (fun j => (h j f).2)
  have hlo := hasSum_le (fun j => (h j f).1) hl hs.hasSum
  have hhi := hasSum_le (fun j => (h j f).2) hs.hasSum hu
  rw [h0] at hlo hhi
  have he : ‖⟪hr.tone 0,f⟫_ℂ‖ ^ 2 = E 0 f := by simp [E,indices,Small.tone]
  have hc := collect hr.tone_unit hp hw f hs
  refine ⟨hc.summable,?_⟩
  simp only [energy,hc.tsum_eq,he] at *
  constructor <;> linarith [E_le 0 f,E_nonneg 0 f,E_nonneg (b 1) f]

end BernoulliFrames
