module

public import BernoulliFrames.Law
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! For a character, zero mean forces a sign change at some digit:
otherwise all its Walsh coefficients vanish. Three differences at such
zeros would give an integer polynomial relation, nontrivial at one. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Polynomial
open scoped ComplexConjugate
namespace BernoulliFrames

variable {r d : ℝ}

theorem Good.transcendental (hr : Good r) : Transcendental ℤ r := by
  rintro ⟨p,hp,hz⟩
  have he : (series p.coeff).sum r = aeval r p := by
    rw [series_eq,aeval_eq_sum_range,tsum_eq_sum (s := Finset.range (p.natDegree+1))]
    · simp only [zsmul_eq_mul]
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < n by omega)]
  have h := hr.uniqueMode p.coeff default default (by rw [he,hz,sub_self])
  apply hp
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  have hn := congrFun h n
  cases n <;> simpa [digits] using hn

private theorem sign_change (g : C(Bits,ℂ)) (hg : ∀ x, ‖g x‖ = 1) (h0 : ∫ x, g x ∂prob = 0)
    (z : ℕ → ℂ) (hz : ∀ i x, x i = false → g (flip i x) = g x * z i) :
    ∃ i, z i = -1 := by
  by_contra! hn
  have vanish (s : Finset ℕ) : ∫ x, W s x * g x ∂prob = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert i s hi ih =>
      let f (x : Bits) := (1 + z i) * (W (insert i s) x * g x) - (1 - z i) * (W s x * g x)
      have odd (x : Bits) (hx : x i = false) : f (flip i x) = -f x := by
        have he : W (insert i s) x = W s x := by simp [W,Finset.prod_insert hi,hx,sgn]
        simp only [f,W_flip,hi,Finset.mem_insert_self,↓reduceIte,hz i x hx,he]
        ring
      have hc : ∫ x, f x ∂prob = 0 := by
        refine cancel_flip i (by unfold f; fun_prop) (fun x => ?_)
        cases hx : x i with
        | false => exact odd x hx
        | true =>
          have he : flip i (flip i x) = x := by
            funext j
            by_cases hj : j = i <;> simp [flip,hj]
          simpa only [he,neg_neg] using congrArg Neg.neg (odd (flip i x) (by simp [flip,hx])).symm
      unfold f at hc
      rw [integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)),
        integral_const_mul,integral_const_mul,ih,mul_zero,sub_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left (fun h => hn i (add_eq_zero_iff_neg_eq.mp h).symm)
  have h : vec g = 0 := by
    apply basis.repr.injective
    rw [map_zero]
    apply lp.ext
    funext s
    rw [HilbertBasis.repr_apply_apply,basis_apply,inner_vec]
    simpa using vanish s
  exact zero_ne_one (α := ℝ) (by simpa [h] using vec_unit hg)

private theorem Small.flip_step (hr : Small r) (d : ℝ) (i : ℕ) (x : Bits) (hx : x i = false) :
    signed r d (flip i x) = signed r d x + d * r^(i+1) := by
  have diff : code r (flip i x) - code r x = r^(i+1) := by
    rw [code,code,← (hr.summable _).tsum_sub (hr.summable _),tsum_eq_single i]
    · simp [flip,hx,bit]
    · intro j hj
      simp [flip,hj]
  rw [hr.signed_eq,hr.signed_eq,sub_eq_iff_eq_add.mp diff]
  ring

def correlation (μ : Measure ℝ) (a b : ℝ) : ℂ :=
  ∫ x, conj (exponential a x) * exponential b x ∂μ

private theorem Small.odd_zero (hr : Small r) {a b : ℝ}
    (h : correlation (bernoulli r d) a b = 0) :
    ∃ (i : ℕ) (n : ℤ), 2 * (b-a) * d * r^(i+1) = 2 * (n:ℝ) + 1 := by
  let g : C(Bits,ℂ) := ⟨fun x => exponential (b-a) (signed r d x),by
    simp_rw [hr.signed_eq]
    have := hr.continuous
    unfold exponential
    fun_prop⟩
  have hg (x) : ‖g x‖ = 1 := by simp [g,exponential,Complex.norm_exp]
  have h0 : ∫ x, g x ∂prob = 0 := by
    have hc : Continuous (fun x => conj (exponential a x) * exponential b x) := by
      unfold exponential
      fun_prop
    rw [correlation,bernoulli,integral_map (hr.signed_mp d).measurable.aemeasurable
      hc.aestronglyMeasurable] at h
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
    simp only [g,ContinuousMap.coe_mk,exponential,← Complex.exp_conj,← Complex.exp_add,
      map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub,map_ofNat]
    congr 1
    ring
  let z (i : ℕ) := exponential (b-a) (d * r^(i+1))
  have hz (i x) (hx : x i = false) : g (flip i x) = g x * z i := by
    simp only [g,z,ContinuousMap.coe_mk,hr.flip_step d i x hx,exponential,Complex.ofReal_add,
      mul_add,Complex.exp_add]
  obtain ⟨i,hi⟩ := sign_change g hg h0 z hz
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hi.trans Complex.exp_pi_mul_I.symm)
  refine ⟨i,n,Complex.ofReal_injective ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
  push_cast at hn ⊢
  linear_combination hn

def HasOrthogonalTriple (μ : Measure ℝ) : Prop :=
  ∃ a b c, correlation μ a b = 0 ∧ correlation μ b c = 0 ∧ correlation μ c a = 0

theorem Good.no_triple (hr : Good r) (d : ℝ) : ¬ HasOrthogonalTriple (bernoulli r d) := by
  rintro ⟨a,b,c,hab,hbc,hca⟩
  obtain ⟨i,u,hu⟩ := hr.odd_zero hab
  obtain ⟨j,v,hv⟩ := hr.odd_zero hbc
  obtain ⟨k,w,hw⟩ := hr.odd_zero hca
  let p : ℤ[X] := C (2*u+1) * X^(j+k) + C (2*v+1) * X^(k+i) + C (2*w+1) * X^(i+j)
  apply hr.transcendental
  refine ⟨p,fun hp => ?_,?_⟩
  · have he := congrArg (Polynomial.eval 1) hp
    simp [p] at he
    omega
  · simp only [p,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
    push_cast
    rw [← hu,← hv,← hw]
    simp only [pow_add,pow_one]
    ring

end BernoulliFrames
