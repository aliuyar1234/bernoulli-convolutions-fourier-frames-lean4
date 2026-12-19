module

public import BernoulliFrames.Generic
public import BernoulliFrames.Orthogonality
import BernoulliFrames.Sampling

/-! A counterexample to Fu–Song–Wang, arXiv:2607.10547v2, Conjecture 5.1. -/
public section
noncomputable section
open MeasureTheory Set
namespace BernoulliFrames

/-- One set of integers works for every dilation, after rescaling. -/
theorem Good.frame {r : ℝ} (hr : Good r) : ∃ S : Set ℤ, ∀ d : ℝ, 0 < d →
    IsFourierFrame (bernoulli r d) ((fun k : ℤ => (k:ℝ)/d) '' S) := by
  let : TopologicalSpace.SeparableSpace H := by
    have hs := ((Set.countable_range (fun s => vec (W s))).isSeparable.span (R := ℂ)).closure
    rw [← Submodule.topologicalClosure_coe,W_dense] at hs
    exact TopologicalSpace.isSeparable_univ_iff.mp hs
  obtain ⟨w,hp,hw⟩ := hr.weighted
  obtain ⟨S,hS⟩ := Sampling.discretize hr.tone_unit hp hw
  exact ⟨S,fun _ hd => hr.transfer hd (by norm_num [Sampling.C]) (by norm_num [Sampling.C]) hS⟩

/-- A dense Gδ of full measure in the stated interval, with a single frequency
set per parameter, valid after scaling for all positive dilations. -/
theorem generic_counterexamples : ∃ G : Set ℝ,
    IsGδ G ∧ G ⊆ Ioo 0 (1/3) ∧ Ioo 0 (1/3) ⊆ closure G ∧ volume (Ioo 0 (1/3) \ G) = 0 ∧
    ∀ r ∈ G, Transcendental ℤ r ∧ ∃ S : Set ℤ, ∀ d : ℝ, 0 < d →
      IsFourierFrame (bernoulli r d) ((fun k : ℤ => (k:ℝ)/d) '' S) ∧
      ¬ HasOrthogonalTriple (bernoulli r d) := by
  have hnull : volume (Ioo 0 (1/3) \ {r | Good r}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ae_good)
    exact fun _ h he => h.2 (he ⟨h.1.1,h.1.2⟩)
  refine ⟨_,good_gdelta,fun _ h => ⟨h.pos,h.third⟩,?_,hnull,?_⟩
  · intro r hr
    apply mem_closure_iff.mpr
    intro U hU hu
    by_contra hn
    refine ((hU.inter isOpen_Ioo).measure_pos volume ⟨r,hu,hr⟩).ne' (measure_mono_null ?_ hnull)
    exact fun x hx => ⟨hx.2,fun h => hn ⟨x,hx.1,h⟩⟩
  · intro r hr
    obtain ⟨S,hS⟩ := hr.frame
    exact ⟨hr.transcendental,S,fun d hd => ⟨hS d hd,hr.no_triple d⟩⟩

theorem counterexample : ∃ r : ℝ, 0 < r ∧ r < 1/3 ∧ (∀ q : ℕ, r ≠ 1 / (q:ℝ)) ∧
    ∀ d : ℝ, 0 < d → HasFourierFrame (bernoulli r d) := by
  obtain ⟨r,_,hr⟩ := good_between le_rfl (by norm_num : (0:ℝ) < 1/3) le_rfl
  obtain ⟨S,hS⟩ := hr.frame
  exact ⟨r,hr.pos,hr.third,hr.not_reciprocal,fun d hd => ⟨_,hS d hd⟩⟩

/-- The symmetric fair law is defined by the series (1.2) in `Law.lean`.
The conclusion negates the proposed equivalence, including its endpoint. -/
theorem not_fu_song_wang_5_1 : ¬ (∀ r d : ℝ, 0 < r → r ≤ 1/2 → 0 < d →
    (HasFourierFrame (bernoulli r d) ↔ ∃ k : ℕ, 0 < k ∧ r = 1 / (2 * (k:ℝ)))) := by
  intro h
  obtain ⟨r,hp,hr,hq,hf⟩ := counterexample
  obtain ⟨k,_,hk⟩ := (h r 1 hp (by linarith) zero_lt_one).mp (hf 1 zero_lt_one)
  exact hq (2*k) (by simpa using hk)

end BernoulliFrames
