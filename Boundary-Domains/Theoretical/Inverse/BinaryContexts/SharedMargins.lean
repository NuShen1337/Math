import Theoretical.Inverse.BinaryContexts.SplitEvents

/-! # Shared variables have one sign and commuting representatives inside each row -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}
variable {D : Questions C V} {T : Table D.Vertex d}

theorem same_margin (h : Fits F D.graph.Adj 0 T) (hf : ∀ c, ∑ a, D.row T c a = 1)
    {c e : C} {i : Fin (D.width c)} {j : Fin (D.width e)}
    (hv : D.name c i = D.name e j) :
    D.eventAt T c i false = D.eventAt T e j false := by
  have ha := margin_total (hf c) i
  have hb := margin_total (hf e) j
  calc
    _ = D.eventAt T c i false * D.eventAt T e j false := by
      have hx := congrArg (D.eventAt T c i false * ·) hb
      rwa [Matrix.mul_add,margin_cross h hv (by decide : false ≠ true),add_zero,
        Matrix.mul_one,eq_comm] at hx
    _ = _ := by
      have hx := congrArg (· * D.eventAt T e j false) ha
      rwa [Matrix.add_mul,margin_cross h hv (by decide : true ≠ false),add_zero,Matrix.one_mul] at hx

theorem observable_formula {c : C} (hf : ∑ a, D.row T c a = 1)
    (i : Fin (D.width c)) :
    D.observable T c i = D.eventAt T c i false + D.eventAt T c i false - 1 := by
  unfold Questions.observable
  rw [← margin_total hf i]
  abel

theorem same_sign (h : Fits F D.graph.Adj 0 T) (hf : ∀ c, ∑ a, D.row T c a = 1)
    {c e : C} {i : Fin (D.width c)} {j : Fin (D.width e)}
    (hv : D.name c i = D.name e j) : D.observable T c i = D.observable T e j := by
  rw [observable_formula (hf c),observable_formula (hf e),same_margin h hf hv]

theorem row_commutes (h : Fits F D.graph.Adj 0 T) {c : C}
    (hf : ∑ a, D.row T c a = 1) (i j : Fin (D.width c)) :
    D.observable T c i * D.observable T c j = D.observable T c j * D.observable T c i := by
  have he : D.eventAt T c i false * D.eventAt T c j false =
      D.eventAt T c j false * D.eventAt T c i false := by
    let A := D.eventAt T c i false
    let B := D.eventAt T c j false
    have hx : (A*B)*(∑ a, D.row T c a)=(B*A)*(∑ a, D.row T c a) := by
      rw [Matrix.mul_sum,Matrix.mul_sum]
      apply sum_congr rfl
      intro a _
      unfold A B
      rw [Matrix.mul_assoc,Matrix.mul_assoc,margin_on_answer h,margin_on_answer h]
      by_cases hi : a.val i=false <;> by_cases hj : a.val j=false <;>
        simp [hi,hj,margin_on_answer h]
    simpa only [hf,Matrix.mul_one] using hx
  rw [observable_formula hf i,observable_formula hf j]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,
    Matrix.mul_one,he]
  abel

end BoundaryDomains.Binary
