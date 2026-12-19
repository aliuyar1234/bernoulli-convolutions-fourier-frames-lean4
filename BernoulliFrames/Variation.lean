module

public import BernoulliFrames.Separation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-! On `0 < t < b < q < 1/3`, agreeing on the first `L` coefficients
makes each fixed derivative differ by at most `C * q^L`. The slack
between `b` and `q` absorbs the falling factorials. -/
public section
noncomputable section
open Filter Set Topology
namespace BernoulliFrames

private def term (z : ℕ → ℤ) (j n : ℕ) (t : ℝ) :=
  (z n : ℝ) * (n.descFactorial j * t^(n-j))

private def major (b q : ℝ) (j n : ℕ) := (n.descFactorial j : ℝ) * (b/q)^n / b^j

variable {b q t : ℝ} {z : ℕ → ℤ}

private theorem major_sum (hb : 0 < b) (hbq : b < q) (j : ℕ) : Summable (major b q j) := by
  have hq := hb.trans hbq
  have h : ‖b/q‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_lt_one hq]; exact hbq
  exact (summable_descFactorial_mul_geometric_of_norm_lt_one j h).div_const _

private theorem term_bound (hbq : b < q) (hq : Small q) (ht : t ∈ Ioo 0 b)
    (hz : ∀ n, |(z n : ℝ)| ≤ 1) (j n : ℕ) : ‖term z j n t‖ ≤ q^n * major b q j n := by
  have ht' := ht.1
  have hb := ht'.trans ht.2
  have hp := hq.pos
  have hpow : t^(n-j) * b^j ≤ b^n := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'.le ht.2.le _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one hb.le (hbq.trans hq.lt_one).le (by omega)
  rw [term,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.descFactorial j : ℝ) * _)]
  refine (mul_le_of_le_one_left (by positivity) (hz n)).trans ?_
  calc (n.descFactorial j : ℝ) * t^(n-j)
      ≤ n.descFactorial j * (b^n / b^j) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr hpow) (by positivity)
    _ = q^n * major b q j n := by rw [major,div_pow]; field_simp

private theorem term_sum (hbq : b < q) (hq : Small q) (ht : t ∈ Ioo 0 b)
    (hz : ∀ n, |(z n : ℝ)| ≤ 1) (j : ℕ) :
    HasSum (fun n => term z j n t) (iteratedDeriv j (series z).sum t) := by
  let I := Ioo 0 b
  let f := fun n (x : ℝ) => (z n : ℝ) * x^n
  have hb := ht.1.trans ht.2
  have hp := hq.pos
  have bound (k n) (x : ℝ) (hx : x ∈ I) : ‖term z k n x‖ ≤ major b q k n :=
    (term_bound hbq hq hx hz k n).trans (mul_le_of_le_one_left
      (by unfold major; positivity) (pow_le_one₀ hp.le hq.lt_one.le))
  have hd (k n : ℕ) : EqOn (iteratedDerivWithin k (f n) I) (term z k n) I := by
    intro x hx
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
    simp only [f,iteratedDeriv_const_mul_field,iteratedDeriv_pow,term]
  have hf (x : ℝ) (hx : x ∈ I) : Summable fun n => f n x := by
    refine (major_sum hb hbq 0).of_norm_bounded fun n => ?_
    simpa [term,f] using bound 0 n x hx
  have hl (k : ℕ) : SummableLocallyUniformlyOn (fun n => iteratedDerivWithin k (f n) I) I := by
    refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_Ioo fun _ hs _ =>
      ⟨_,major_sum hb hbq k,fun n x hx => ?_⟩
    rw [hd k n (hs hx)]
    exact bound k n x (hs hx)
  have he : (series z).sum = fun x => ∑' n, f n x := funext (series_eq z)
  rw [he,← iteratedDerivWithin_of_isOpen isOpen_Ioo ht,
    iteratedDerivWithin_tsum (f := f) j isOpen_Ioo ht hf (fun k _ _ => hl k) (fun n k x _ hx => ?_)]
  · rw [tsum_congr (fun n => hd j n ht)]
    exact ((major_sum hb hbq j).of_norm_bounded fun n => bound j n t ht).hasSum
  · have hu : DifferentiableOn ℝ (term z k n) I := by unfold term; fun_prop
    exact (hu.congr (hd k n)).differentiableAt (isOpen_Ioo.mem_nhds hx)

theorem common_prefix (hb : 0 < b) (hbq : b < q) (hq : Small q) (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Ioo 0 b, ∀ u v u' v' : Bits, ∀ L : ℕ,
      (∀ n < L, digits u v n = digits u' v' n) →
      ‖iteratedDeriv j (series (digits u v)).sum t -
        iteratedDeriv j (series (digits u' v')).sum t‖ ≤ C * q^L := by
  refine ⟨2 * ∑' n, major b q j n,fun t ht u v u' v' L h => ?_⟩
  have hs := (term_sum hbq hq ht (digits_bound u v) j).sub
    (term_sum hbq hq ht (digits_bound u' v') j)
  rw [← hs.tsum_eq,mul_right_comm]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans (hasSum_le (fun n => ?_)
    hs.summable.norm.hasSum ((major_sum hb hbq j).hasSum.mul_left (2 * q^L)))
  have hp := hq.pos
  by_cases hn : n < L
  · simp only [term,h n hn,sub_self,norm_zero]
    unfold major
    positivity
  · refine (norm_sub_le _ _).trans ((add_le_add (term_bound hbq hq ht (digits_bound u v) j n)
      (term_bound hbq hq ht (digits_bound u' v') j n)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le hq.lt_one.le (not_lt.mp hn)) zero_le_two)
      (by unfold major; positivity)

end BernoulliFrames
