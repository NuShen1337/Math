import Statement.Inverse.KernelDecision.KernelTests
import Theoretical.Foundations.FiniteTest.FormulaMatrices

/-! # Real coordinates for all gate, path and witness matrices -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem mat_zero (x : Assignment) : mat x d (target 0) = 0 := by simp [target_value]

theorem mat_one (x : Assignment) : mat x d (target 1) = 1 := by simp [target_value]

theorem step_matrix (c : Packet) (x : Assignment) (i a t : ℕ) :
    wordValue (unpack x d c) (prefixWord c i a (t+1)) =
      mat x d (gate c i a t) * wordValue (unpack x d c) (prefixWord c i a t) := by
  by_cases h : (slot c i a t).1 < vars c
  · by_cases he : (slot c i a t).2 = 0
    · simp [prefixWord,gate,h,he,wordValue,letter,Atom.read,Atom.term,Program.eval,unpack]
    · simp [prefixWord,gate,h,he,wordValue,letter,Atom.read,Atom.term,Program.eval,unpack,adj_value]
  · simp [prefixWord,gate,h,mat_one]

theorem read_witness (c : Packet) (X : Table (Fin (vars c)) d) (W : Square d) (b : ℝ) :
    mat (write c X W b) d witness = W := by
  ext i j
  simp [mat,FiniteTest.join,witness,coords,Term.evaluate,write]

theorem read_variables (c : Packet) (X : Table (Fin (vars c)) d) (W : Square d) (b : ℝ) :
    unpack (write c X W b) d c = X := by
  funext u
  ext i j
  simp [unpack,mat,FiniteTest.join,input,coords,Term.evaluate,write]

theorem read_wire (c : Packet) (X : Table (Fin (vars c)) d) (W : Square d) (b : ℝ)
    (i a t : ℕ) :
    mat (write c X W b) d (wire i a t) = wordValue X (prefixWord c i a t) * W := by
  ext r s
  simp [mat,FiniteTest.join,wire,coords,Term.evaluate,write]

theorem entries_independent (c : Packet) (X : Table (Fin (vars c)) d) (W : Square d) (b : ℝ) :
    (entries d witness (target 0)).evaluate (write c X W b) =
      (entries d witness (target 0)).evaluate (write c X W 0) := by
  simp only [entries,num_value]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : i.val = j.val <;>
    simp [gap_value,witness,coords,write,target,Term.evaluate,Term.sq,he]

theorem choose_nonzero (c : Packet) (X : Table (Fin (vars c)) d) {W : Square d}
    (hW : W ≠ 0) : ∃ b, (nonzero d).evaluate (write c X W b) = 0 := by
  let z := (entries d witness (target 0)).evaluate (write c X W 0)
  have hz : z ≠ 0 := fun h => hW (by
    have hh := (entries_zero _ _ _ _).2.mp h
    rwa [read_witness,mat_zero] at hh)
  refine ⟨z⁻¹,(gap_zero _ _ _).2.mpr ?_⟩
  rw [Term.evaluate,Term.evaluate,entries_independent,Rat.cast_one]
  exact inv_mul_cancel₀ hz

end BoundaryDomains.KernelDecision
