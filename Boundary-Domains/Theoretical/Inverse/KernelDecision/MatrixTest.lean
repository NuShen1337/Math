import Theoretical.Inverse.KernelDecision.PathEquations

/-! # An exact finite order test for a simultaneous nonzero kernel -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem unit_test (c : Packet) (x : Assignment) (d : ℕ) :
    0 ≤ (unitaries c d).evaluate x ∧ ((unitaries c d).evaluate x = 0 ↔
      ∀ u, unpack x d c u ∈ unitary (Square d)) := by
  unfold unitaries
  apply total_zero
  intro i
  refine ⟨(entries_zero _ _ _ _).1,(entries_zero _ _ _ _).2.trans ?_⟩
  rw [times_eval,adj_value,mat_one]
  exact ⟨fun h => ⟨h,mul_eq_one_comm.mp h⟩,fun h => h.1⟩

theorem matrix_test (c : Packet) (d : ℕ) :
    ZeroExists (test c d) ↔
      ∃ (X : Table (Fin (vars c)) d) (W : Square d), W ≠ 0 ∧
        (∀ u, X u ∈ unitary (Square d)) ∧
        ∀ i : Fin (rows c), residual c X i * W = 0 := by
  have h (x : Assignment) := total_zero (n:=rows c) (f:=rowEq c d)
    (P:=fun i => (∀ a : Fin (width c), ∀ t ≤ depth c, mat x d (wire i a t) =
      wordValue (unpack x d c) (prefixWord c i a t) * mat x d witness) ∧
      residual c (unpack x d c) i * mat x d witness = 0)
    fun i => check_row c x d i
  have hs (x : Assignment) := plus_zero (unit_test c x d).1 (h x).1
  have hw (x : Assignment) : 0 ≤ (nonzero d).evaluate x := (gap_zero x _ _).1
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hv,hf⟩ := (plus_zero (hw x) (hs x).1).2.mp hx
    obtain ⟨hu,he⟩ := (hs x).2.mp hf
    refine ⟨unpack x d c,mat x d witness,?_,(unit_test _ _ _).2.mp hu,fun i => ((h x).2.mp he i).2⟩
    intro hz
    have hh := (gap_zero _ _ _).2.mp hv
    have hk := (entries_zero x d witness (target 0)).2.mpr (hz.trans (mat_zero x).symm)
    rw [Term.evaluate,Term.evaluate,hk,mul_zero,Rat.cast_one] at hh
    exact zero_ne_one hh
  · rintro ⟨X,W,hw',hu,he⟩
    obtain ⟨b,hb⟩ := choose_nonzero c X hw'
    let x := write c X W b
    refine ⟨x,(plus_zero (hw x) (hs x).1).2.mpr ⟨hb,(hs x).2.mpr
      ⟨(unit_test _ _ _).2.mpr ?_,(h x).2.mpr ?_⟩⟩⟩
    · rwa [read_variables]
    · intro i
      dsimp only [x]
      rw [read_variables,read_witness]
      exact ⟨fun a t _ => read_wire _ _ _ _ _ _ _,he i⟩

end BoundaryDomains.KernelDecision
