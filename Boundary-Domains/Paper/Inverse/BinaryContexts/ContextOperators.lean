import Theoretical.Inverse.BinaryContexts.RecordedSigns
import Paper.Inverse.BinaryContexts.ModelAssignments

/-! # Reading the joint atoms of every recorded question -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}
variable {D : Questions C V} {T : Table D.Vertex d}
variable {X : Table V d}

theorem atom_on_answer (h : Fits F D.graph.Adj 0 T) (hf : ∀ c, ∑ a, D.row T c a = 1)
    (ho : ∀ v, Symmetry 1 (X v)) (hx : ∀ c i, X (D.name c i) = D.observable T c i)
    (c : C) (a : Fin (D.width c) → Bool) (b : D.Answers c) :
    D.atom X c a * D.row T c b = if a = b.val then D.row T c b else 0 := by
  have he (i : Fin (D.width c)) :
      spectral 1 (X (D.name c i)) (a i) = D.eventAt T c i (a i) := by
    rw [hx,recorded_spectral (hf c)]
  have hm (i j : Fin (D.width c)) :
      X (D.name c i)*X (D.name c j) = X (D.name c j)*X (D.name c i) := by
    rw [hx,hx,row_commutes h (hf c)]
  split_ifs with hn
  · apply product_fixed
    intro i
    rw [he,margin_on_answer h,hn,ite_eq_left rfl]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hs := (absorb_atom (D:=D) (c:=c) ho hm a i).2
  rw [← hs,Matrix.mul_assoc,he,margin_on_answer h,ite_eq_right hi.symm,Matrix.mul_zero]

theorem atom_expansion (h : Fits F D.graph.Adj 0 T) (hf : ∀ c, ∑ a, D.row T c a = 1)
    (ho : ∀ v, Symmetry 1 (X v)) (hx : ∀ c i, X (D.name c i) = D.observable T c i)
    (c : C) (a : Fin (D.width c) → Bool) :
    D.atom X c a = ∑ b : D.Answers c, if a = b.val then D.row T c b else 0 := by
  conv_lhs => rw [← Matrix.mul_one (D.atom X c a),← hf c,Matrix.mul_sum]
  exact sum_congr rfl fun b _ => atom_on_answer h hf ho hx c a b

theorem read_atoms (h : Fits F D.graph.Adj 0 T) (hf : ∀ c, ∑ a, D.row T c a = 1)
    (ho : ∀ v, Symmetry 1 (X v)) (hx : ∀ c i, X (D.name c i) = D.observable T c i) :
    D.realize X = T ∧ ∀ c a, D.accepts c a = false → D.atom X c a = 0 := by
  constructor
  · funext ⟨c,b⟩
    change D.atom X c b.val = D.row T c b
    rw [atom_expansion h hf ho hx,sum_eq_single_of_mem b (mem_univ b),ite_eq_left rfl]
    intro e _ hn
    exact ite_eq_right fun he => hn (Subtype.ext he.symm)
  intro c a ha
  rw [atom_expansion h hf ho hx]
  apply sum_eq_zero
  intro b _
  apply ite_eq_right
  intro he
  rw [he,b.property] at ha
  contradiction

end BoundaryDomains.Binary
