module

public import BernoulliFrames.Energy
public import Mathlib.MeasureTheory.Integral.Prod

/-! Converting kernel identities to genuine `L²` estimates. We use the
product probability and integrate against `conj(f x) * f y`. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace
namespace BernoulliFrames

abbrev Kernel := Bits → Bits → ℂ
def gram (u : C(Bits,ℂ)) : Kernel := fun x y => u x * conj (u y)
def density (f : H) (z : Bits × Bits) : ℂ := conj (f z.1) * f z.2
def form (K : Kernel) (f : H) : ℝ :=
  (∫ z, K z.1 z.2 * density f z ∂prob.prod prob).re
def Smooth (K : Kernel) := Continuous (fun z : Bits × Bits => K z.1 z.2)

theorem density_int (f : H) : Integrable (density f) (prob.prod prob) := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  have h : Integrable (fun x => conj (f x)) prob := by
    refine hf.norm.mono' ?_ ?_
    · exact (continuous_star.comp_stronglyMeasurable (Lp.stronglyMeasurable f)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by simp
  exact h.mul_prod hf

theorem form_int {K : Kernel} (hK : Smooth K) (f : H) :
    Integrable (fun z : Bits × Bits => K z.1 z.2 * density f z) (prob.prod prob) := by
  unfold Smooth at hK
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (density_int f).bdd_mul hK.aestronglyMeasurable (Eventually.of_forall fun z => hb z trivial)

theorem gram_cont (u : C(Bits,ℂ)) : Smooth (gram u) := by
  unfold Smooth gram
  fun_prop

theorem integral_inner_vec (u : C(Bits,ℂ)) (f : H) :
    ⟪vec u, f⟫_ℂ = ∫ x, conj (u x) * f x ∂prob := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_vec u] with x hx
  rw [hx,RCLike.inner_apply']

theorem gram_integral (u : C(Bits,ℂ)) (f : H) :
    (∫ z, gram u z.1 z.2 * density f z ∂prob.prod prob) = (↑(‖⟪vec u, f⟫_ℂ‖ ^ 2) : ℂ) := by
  rw [integral_inner_vec,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
    ← integral_conj,← integral_prod_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by simp only [gram,density,map_mul,starRingEnd_self_apply]; ring

theorem form_gram (u : C(Bits,ℂ)) (f : H) : form (gram u) f = ‖⟪vec u, f⟫_ℂ‖ ^ 2 := by
  rw [form,gram_integral,Complex.ofReal_re]

theorem form_sum {ι : Type} (s : Finset ι) (K : ι → Kernel) (hc : ∀ i ∈ s, Smooth (K i))
    (f : H) : form (fun x y => ∑ i ∈ s, K i x y) f = ∑ i ∈ s, form (K i) f := by
  simp only [form,Finset.sum_mul]
  rw [integral_finsetSum s (fun i hi => form_int (hc i hi) f),Complex.re_sum]

theorem gram_series {ι : Type} [Countable ι] {w : ι → ℝ} {u : ι → C(Bits,ℂ)} {K : Kernel}
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i x, ‖u i x‖ = 1)
    (he : ∀ x y, HasSum (fun i => (w i : ℂ) * gram (u i) x y) (K x y)) :
    Summable w ∧ Smooth K ∧ ∀ f : H, HasSum (fun i => w i * ‖⟪vec (u i), f⟫_ℂ‖ ^ 2) (form K f) := by
  have hn (i : ι) (x y : Bits) : ‖(w i : ℂ) * gram (u i) x y‖ = w i := by
    simp [gram,hu,abs_of_nonneg (hw i)]
  have hs : Summable w := (he default default).summable.norm.congr (fun i => hn i _ _)
  refine ⟨hs,?_,?_⟩
  · simp_rw [Smooth,← fun x y => (he x y).tsum_eq]
    refine continuous_tsum (fun i => ?_) hs (fun i z => (hn i _ _).le)
    exact continuous_const.mul (gram_cont _)
  intro f
  let F := fun (i : ι) (z : Bits × Bits) => (w i : ℂ) * gram (u i) z.1 z.2 * density f z
  have hi (i) : Integrable (F i) (prob.prod prob) := by
    simpa only [F,mul_assoc] using (form_int (gram_cont (u i)) f).const_mul (w i : ℂ)
  have hb : Summable fun i => ∫ z, ‖F i z‖ ∂prob.prod prob := by
    refine (hs.mul_right (∫ z, ‖density f z‖ ∂prob.prod prob)).congr fun i => ?_
    simp only [F,norm_mul (_ * _) (density f _),hn,integral_const_mul]
  have h := Complex.hasSum_re (hasSum_integral_of_summable_integral_norm hi hb)
  have eq (z : Bits × Bits) : ∑' i, F i z = K z.1 z.2 * density f z :=
    ((he _ _).mul_right (density f z)).tsum_eq
  simp_rw [eq] at h
  exact h.congr_fun fun i => by
    simp only [F,mul_assoc (w i : ℂ), integral_const_mul,gram_integral,
      ← Complex.ofReal_mul, Complex.ofReal_re]

def grid (s : Finset ℕ) (x y : Bits) : ℝ :=
  if s.restrict x = s.restrict y then 2 ^ s.card else 0

theorem grid_expand (s : Finset ℕ) (x y : Bits) :
    (grid s x y : ℂ) = ∑ t ∈ s.powerset, gram (W t) x y := by
  simp only [gram,W_conj]
  simp only [W,ContinuousMap.coe_mk,← Finset.prod_mul_distrib,← Finset.prod_one_add]
  unfold grid
  split_ifs with h
  · have hc (i : ℕ) (hi : i ∈ s) : 1 + sgn (x i) * sgn (y i) = 2 := by
      have : x i = y i := congrFun h ⟨i,hi⟩
      rw [this,sgn_mul]; norm_num
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
    simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Complex.ofReal_zero]
    symm
    apply Finset.prod_eq_zero i.2
    change x i ≠ y i at hi
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy,sgn] at hi ⊢

theorem grid_cont (s : Finset ℕ) : Smooth (fun x y => (grid s x y : ℂ)) := by
  simp_rw [Smooth,grid_expand]
  exact continuous_finsetSum _ fun i _ => gram_cont (W i)

theorem grid_bound (s : Finset ℕ) (f : H) :
    (∫ z, grid s z.1 z.2 * ‖density f z‖ ∂prob.prod prob) ≤ ‖f‖ ^ 2 ∧
    Integrable (fun z => grid s z.1 z.2 * ‖density f z‖) (prob.prod prob) := by
  have hc : Continuous (fun z : Bits × Bits => grid s z.1 z.2) := by
    simpa [Function.comp_def] using Complex.continuous_re.comp (show Continuous
      (fun z : Bits × Bits => (grid s z.1 z.2 : ℂ)) from grid_cont s)
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi := (density_int f).norm.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun z => hb z trivial)
  refine ⟨?_,hi⟩
  have hm : MemLp (fun x => (‖f x‖ : ℂ)) 2 prob := (Lp.memLp f).norm.ofReal
  let g : H := hm.toLp _
  have hg : ‖g‖ ≤ ‖f‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]; simp)
  have heq : (∫ z, grid s z.1 z.2 * ‖density f z‖ ∂prob.prod prob) =
      form (fun x y => (grid s x y : ℂ)) g := by
    rw [form, ← RCLike.re_to_complex, ← integral_re (form_int (grid_cont s) g)]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hm.coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hm.coeFn_toLp] with z hx hy
    dsimp only [Function.comp_apply] at hx hy
    simp only [g,density,hx,hy,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,
      norm_mul,RCLike.norm_conj,RCLike.re_to_complex]
  simp_rw [heq,grid_expand]
  rw [form_sum s.powerset (fun t => gram (W t)) (fun _ _ => gram_cont _)]
  simp_rw [form_gram]
  exact (W_ortho.sum_inner_products_le g).trans (pow_le_pow_left₀ (norm_nonneg _) hg 2)

theorem form_cmp {K U : Kernel} (hK : Smooth K) (hU : Smooth U) {ε : ℝ} (he : 0 ≤ ε)
    {s : Finset ℕ} (h : ∀ x y, ‖K x y - U x y‖ ≤ ε * grid s x y) (f : H) :
    |form K f - form U f| ≤ ε * ‖f‖ ^ 2 := by
  rw [form, form, ← Complex.sub_re, ← integral_sub (form_int hK f) (form_int hU f)]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_of_norm_le
    ((grid_bound s f).2.const_mul ε) ?_).trans ?_)
  · exact Eventually.of_forall fun z => by
      rw [← sub_mul,norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (grid_bound s f).1 he

end BernoulliFrames
