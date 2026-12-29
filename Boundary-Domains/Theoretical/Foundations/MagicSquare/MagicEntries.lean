import Theoretical.Foundations.MagicSquare.PauliPairs
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Rational entries of the two-qubit observables and the local projectors -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem tensor_entries {F : Coeff} {A B : Square 2} (ha : Entries F A) (hb : Entries F B) :
    Entries F (tensor A B) := by
  intro i j
  exact Coeff.mul (ha (qubits.symm i).1 (qubits.symm j).1)
    (hb (qubits.symm i).2 (qubits.symm j).2)

theorem board_entries (F : Coeff) (p : Fin 3 × Fin 3) : Entries F (board p) := by
  have hx : Entries F X := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact F.zero | exact F.one
  have hz : Entries F Z := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact F.zero | exact F.one | exact Coeff.neg F.one
  have hy : Entries F (tensor Y Y) := by
    rw [← two_crossings]
    exact (tensor_entries hx hz).mul (tensor_entries hz hx)
  have hi : Entries F (1 : Square 2) := Entries.one _
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j
  · exact tensor_entries hx hi
  · exact tensor_entries hi hx
  · exact tensor_entries hx hx
  · exact tensor_entries hi hz
  · exact tensor_entries hz hi
  · exact tensor_entries hz hz
  · exact tensor_entries hx hz
  · exact tensor_entries hz hx
  · exact hy

theorem select_entries {d : ℕ} {A : Square d} {F : Coeff} (ha : Entries F A) (b : Bool) :
    Entries F (selectSign A b) := by
  have hb : Entries F (withSign b A) := by cases b; exact ha; exact ha.neg
  apply ((Entries.one F).add hb).smul
  exact Coeff.inv (by rw [show (2 : ℂ) = 1+1 by norm_num]; exact Coeff.add F.one F.one)

theorem table_entries (F : Coeff) (v : Vertex) : Entries F (table v) :=
  (select_entries (board_entries F (cell v.1 0)) v.2.1).mul
    (select_entries (board_entries F (cell v.1 1)) v.2.2)

end BoundaryDomains.Magic
