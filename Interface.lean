module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import BernoulliFrames
import BernoulliFrames.Sampling

/-! These two types use only Lean and Mathlib. The proof terms must fit them
by definitional equality, with no change-of-variables or implication lemma. -/
public section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal ComplexConjugate

/-- Negation of Fu–Song–Wang, arXiv:2607.10547v2, Conjecture 5.1,
using the random series (1.2) and the frame definition (2.1). -/
theorem exact_negation : ¬ (∀ r d : ℝ, 0 < r → r ≤ 1/2 → 0 < d →
    let coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • dirac false + (2 : ℝ≥0∞)⁻¹ • dirac true
    let μ : Measure ℝ := (infinitePi fun _ : ℕ => coin).map fun ω =>
      ∑' i : ℕ, d * (if ω i then 1 else -1) * r^(i+1) / 2
    let F (f : Lp ℂ 2 μ) (t : ℝ) :=
      ∫ x, conj (Complex.exp (2 * Real.pi * Complex.I * t * x)) * f x ∂μ
    (∃ Λ : Set ℝ, Λ.Countable ∧ ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ f : Lp ℂ 2 μ,
      Summable (fun t : Λ => ‖F f t‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ ∑' t : Λ, ‖F f t‖ ^ 2 ∧ ∑' t : Λ, ‖F f t‖ ^ 2 ≤ B * ‖f‖ ^ 2) ↔
    ∃ k : ℕ, 0 < k ∧ r = 1 / (2 * (k:ℝ))) :=
  BernoulliFrames.not_fu_song_wang_5_1

/-- The positive result, including the order of the frequency and dilation
quantifiers and the obstruction for arbitrary real frequencies. -/
theorem generic_frames : ∃ G : Set ℝ,
    IsGδ G ∧ G ⊆ Ioo 0 (1/3) ∧ Ioo 0 (1/3) ⊆ closure G ∧ volume (Ioo 0 (1/3) \ G) = 0 ∧
    ∀ r ∈ G, Transcendental ℤ r ∧ ∃ S : Set ℤ, ∀ d : ℝ, 0 < d →
      let coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • dirac false + (2 : ℝ≥0∞)⁻¹ • dirac true
      let μ : Measure ℝ := (infinitePi fun _ : ℕ => coin).map fun ω =>
        ∑' i : ℕ, d * (if ω i then 1 else -1) * r^(i+1) / 2
      let e (t x : ℝ) := Complex.exp (2 * Real.pi * Complex.I * t * x)
      let F (f : Lp ℂ 2 μ) (t : ℝ) := ∫ x, conj (e t x) * f x ∂μ
      let Λ := (fun k : ℤ => (k:ℝ)/d) '' S
      (Λ.Countable ∧ ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ f : Lp ℂ 2 μ,
        Summable (fun t : Λ => ‖F f t‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ ∑' t : Λ, ‖F f t‖ ^ 2 ∧ ∑' t : Λ, ‖F f t‖ ^ 2 ≤ B * ‖f‖ ^ 2) ∧
      ¬ ∃ a b c : ℝ, (∫ x, conj (e a x) * e b x ∂μ) = 0 ∧
        (∫ x, conj (e b x) * e c x ∂μ) = 0 ∧ (∫ x, conj (e c x) * e a x ∂μ) = 0 :=
  BernoulliFrames.generic_counterexamples

#print axioms exact_negation
#print axioms generic_frames
#print axioms BernoulliFrames.not_fu_song_wang_5_1
#print axioms BernoulliFrames.counterexample
#print axioms BernoulliFrames.generic_counterexamples
#print axioms BernoulliFrames.ae_good
#print axioms BernoulliFrames.Good.weighted
#print axioms BernoulliFrames.Good.frame
#print axioms BernoulliFrames.Good.no_triple
#print axioms BernoulliFrames.Small.probability
#print axioms BernoulliFrames.Sampling.discretize
#print axioms Matrix.kadisonSinger_iterated_partition
