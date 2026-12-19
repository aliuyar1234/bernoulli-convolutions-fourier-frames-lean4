module

public import BernoulliFrames.Tent
public import Mathlib.Probability.ProductMeasure

/-! The fair product and the Walsh basis. Flipping one bit proves both
orthogonality and the more general cancellation needed after the cutoff. -/
@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set ContinuousMap Algebra Submodule
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace BernoulliFrames

def fair : Measure Bool := (2 : ℝ≥0∞)⁻¹ • dirac false + (2 : ℝ≥0∞)⁻¹ • dirac true

instance : IsProbabilityMeasure fair := by
  constructor
  simp [fair,ENNReal.inv_two_add_inv_two]

def prob := infinitePi (fun _ : ℕ => fair)

instance : IsProbabilityMeasure prob := by unfold prob; infer_instance

abbrev H := Lp ℂ 2 prob
abbrev vec (v : C(Bits,ℂ)) : H := ContinuousMap.toLp 2 prob ℂ v

def flip (i : ℕ) (x : Bits) : Bits := fun j => if j = i then !(x j) else x j

@[fun_prop] theorem cont_flip (i : ℕ) : Continuous (flip i) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i <;> simp only [flip,hj,↓reduceIte] <;> fun_prop

theorem flip_map (i : ℕ) : prob.map (flip i) = prob := by
  let f := fun (j : ℕ) (b : Bool) => if j = i then !b else b
  have hf (j : ℕ) : Measurable (f j) := measurable_of_finite _
  have hc (j : ℕ) : fair.map (f j) = fair := by
    unfold fair
    rw [Measure.map_add _ _ (hf j), Measure.map_smul _ (hf j).aemeasurable,
      Measure.map_smul _ (hf j).aemeasurable, map_dirac' (hf j), map_dirac' (hf j)]
    by_cases h : j = i <;> simp [f,h,add_comm]
  unfold prob flip
  rw [infinitePi_map_pi (f := f) _ hf]
  simp_rw [hc]

theorem cancel_flip (i : ℕ) {g : Bits → ℂ} (hg : Continuous g)
    (he : ∀ x, g (flip i x) = -g x) : ∫ x, g x ∂prob = 0 := by
  have h := integral_map ((cont_flip i).measurable.aemeasurable (μ := prob)) hg.aestronglyMeasurable
  simp only [flip_map,he,integral_neg] at h
  apply (mul_eq_zero.mp (show (2 : ℂ) * (∫ x, g x ∂prob) = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h)).resolve_left two_ne_zero

def sgn (b : Bool) : ℂ := if b then -1 else 1

@[fun_prop] theorem cont_sgn : Continuous sgn := continuous_of_discreteTopology

@[simp] theorem sgn_mul (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
@[simp] theorem sgn_conj (b : Bool) : conj (sgn b) = sgn b := by cases b <;> simp [sgn]
@[simp] theorem sgn_norm (b : Bool) : ‖sgn b‖ = 1 := by cases b <;> simp [sgn]

def W (s : Finset ℕ) : C(Bits,ℂ) := ⟨fun x => ∏ i ∈ s, sgn (x i),by fun_prop⟩

@[simp] theorem W_empty : W ∅ = 1 := by ext1; simp [W]
@[simp] theorem W_conj (s : Finset ℕ) (x : Bits) : conj (W s x) = W s x := by simp [W]

@[simp] theorem W_norm (s : Finset ℕ) (x : Bits) : ‖W s x‖ = 1 := by
  simp [W,norm_prod]

@[simp] theorem W_sq (s : Finset ℕ) (x : Bits) : W s x * W s x = 1 := by
  simp [W, ← Finset.prod_mul_distrib]

theorem W_flip (s : Finset ℕ) (i : ℕ) (x : Bits) :
    W s (flip i x) = if i ∈ s then -W s x else W s x := by
  have aux (j : ℕ) : sgn (flip i x j) = (if j = i then -1 else 1) * sgn (x j) := by
    by_cases h : j = i
    · subst j; cases hx : x i <;> simp [flip,sgn,hx]
    · simp [flip,h]
  simp only [W,ContinuousMap.coe_mk,aux,Finset.prod_mul_distrib,Finset.prod_ite_eq']
  simp [ite_mul]

theorem W_mul (s t : Finset ℕ) : W s * W t = W ((s \ t) ∪ (t \ s)) := by
  have hd : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1
  have aux (a b : Finset ℕ) (x : Bits) : W a x = W (a \ b) x * W (a ∩ b) x := by
    have ds : Disjoint (a \ b) (a ∩ b) := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').2
    simp only [W, ContinuousMap.coe_mk]
    rw [← Finset.prod_union ds]
    congr 1
    ext i
    simp
  ext1 x
  rw [ContinuousMap.mul_apply,aux s t,aux t s,Finset.inter_comm t s,mul_mul_mul_comm,W_sq,mul_one]
  simp only [W,ContinuousMap.coe_mk,Finset.prod_union hd]

theorem coe_vec (v : C(Bits,ℂ)) : vec v =ᵐ[prob] v := coeFn_toLp prob v

theorem inner_vec (u v : C(Bits,ℂ)) :
    ⟪vec u, vec v⟫_ℂ = ∫ x, conj (u x) * v x ∂prob := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_vec u, coe_vec v] with x hx hy
  rw [hx,hy,RCLike.inner_apply']

theorem W_perp {s t : Finset ℕ} {i : ℕ} (hi : i ∈ s) (hj : i ∉ t)
    (u : C(Bits,ℂ)) (hu : ∀ x, u (flip i x) = u x) :
    ⟪vec (u * W s), vec (W t)⟫_ℂ = 0 := by
  rw [inner_vec]
  apply cancel_flip i (by fun_prop)
  intro x
  simp [W_flip,hi,hj,hu]

theorem W_ortho : Orthonormal ℂ (fun s => vec (W s)) := by
  rw [orthonormal_iff_ite]
  intro s t
  split_ifs with h
  · subst t; rw [inner_vec]; simp
  · obtain ⟨i,hi⟩ := not_forall.mp (Finset.ext_iff.not.mp h)
    by_cases his : i ∈ s
    · simpa using W_perp his (t := t) (fun ht => hi (iff_of_true his ht)) 1 (by simp)
    · rw [← inner_conj_symm]
      have hit : i ∈ t := by by_contra hn; exact hi (iff_of_false his hn)
      simpa using congrArg (starRingEnd ℂ) (W_perp hit his 1 (by simp))

private def walshAlg : StarSubalgebra ℂ C(Bits,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range W)
  star_mem' := by
    change Algebra.adjoin ℂ (range W) ≤ star (Algebra.adjoin ℂ (range W))
    refine adjoin_le ?_
    rintro _ ⟨s,rfl⟩
    exact subset_adjoin ⟨s, by ext1 x; simp [star_apply]⟩

private theorem W_total : (span ℂ (range W)).topologicalClosure = ⊤ := by
  have hspan : walshAlg.toSubalgebra.toSubmodule = span ℂ (range W) := by
    apply adjoin_eq_span_of_subset
    refine Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨∅,W_empty⟩ ?_ hx
    rintro _ _ _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨_,(W_mul s t).symm⟩
  have hsep : walshAlg.SeparatesPoints := by
    intro x y h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine ⟨_,⟨W {i},subset_adjoin ⟨{i},rfl⟩,rfl⟩,?_⟩
    cases hx : x i <;> cases hy : y i <;> simp [W,hx,hy,sgn] at hi ⊢ <;> norm_num
  rw [← hspan]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (starSubalgebra_topologicalClosure_eq_top_of_separatesPoints walshAlg hsep)

theorem W_dense : (span ℂ (range fun s => vec (W s))).topologicalClosure = ⊤ := by
  convert! (toLp_denseRange ℂ prob ℂ (by simp : (2 : ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule
    W_total
  rw [map_span,range_comp']
  rfl

def basis : HilbertBasis (Finset ℕ) ℂ H := HilbertBasis.mk W_ortho W_dense.ge

@[simp] theorem basis_apply (s : Finset ℕ) : basis s = vec (W s) := by
  simp [basis, HilbertBasis.coe_mk]

end BernoulliFrames
