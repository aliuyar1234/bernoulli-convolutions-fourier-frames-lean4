module

public import BernoulliFrames.Coding
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-! A finite box of modes and its overlap with every signed bit shift. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace BernoulliFrames

abbrev Cube (J : Finset ℕ) := J → Bool
abbrev Lattice (J : Finset ℕ) := J → ℤ

variable {J : Finset ℕ}

def inside (A : Finset (Lattice J)) (d : Lattice J) := A.filter fun a => a-d ∈ A

theorem exists_box (J : Finset ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Finset (Lattice J), 0 < A.card ∧
      ∀ d : Lattice J, (∀ j, -1 ≤ d j ∧ d j ≤ 1) →
        (1-ε) * (A.card : ℝ) ≤ (inside A d).card := by
  have ht : Tendsto (fun N : ℕ => ((N : ℝ) / (N+2))^J.card) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ => (N : ℝ) / (N+2)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub this
      rw [sub_zero] at hl
      exact hl.congr fun N => by field_simp; ring
    simpa using h.pow J.card
  obtain ⟨N,hN⟩ := (ht.eventually (lt_mem_nhds (by linarith : 1-ε < 1))).exists
  let A := Fintype.piFinset (fun _ : J => Finset.Icc (0 : ℤ) (N+1))
  let B := Fintype.piFinset (fun _ : J => Finset.Icc (1 : ℤ) N)
  have hA : A.card = (N+2)^J.card := by
    simp [A,Int.card_Icc]
    congr 1
  have hB : B.card = N^J.card := by
    simp [B,Int.card_Icc]
  refine ⟨A,by rw [hA]; positivity,fun d hd => ?_⟩
  have hs : B ⊆ inside A d := by
    intro a ha
    have hb (j : J) : 1 ≤ a j ∧ a j ≤ N := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha j)
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_,
      Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_⟩
    · have := hb j
      constructor <;> omega
    · have := hb j
      have := hd j
      simp only [Pi.sub_apply]
      constructor <;> omega
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hs))
  rw [hA,hB]
  push_cast
  change 1-ε < ((N : ℝ) / (N+2)) ^ J.card at hN
  rw [div_pow, lt_div_iff₀ (by positivity)] at hN
  exact hN.le

def color (a : Lattice J) : Cube J := fun i => decide (a i % 2 = 1)

def delta (J : Finset ℕ) (x y : Bits) : Lattice J := fun i => digits x y (i+1)

theorem delta_small (J : Finset ℕ) (x y : Bits) (i : J) :
    -1 ≤ delta J x y i ∧ delta J x y i ≤ 1 := by
  unfold delta
  exact_mod_cast abs_le.mp (digits_bound x y (i+1))

theorem color_eq {a b : Lattice J} {x y : Bits} (he : a-b = delta J x y) :
    color a = color b ↔ J.restrict x = J.restrict y := by
  have h (i : J) : color a i = color b i ↔ x i = y i := by
    have hi := congrFun he i
    simp only [color, Pi.sub_apply, delta, digits] at hi ⊢
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy,bit] at hi ⊢ <;> omega
  simp only [funext_iff, h, Finset.restrict]

end BernoulliFrames
