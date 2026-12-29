import Theoretical.Inverse.Printer.SensorEval

/-! # Contractions for a fixed set of core registers -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {g : Core → Square d} {P Z W : Square d}

theorem fixed_defects (h : Registers F P Z W) : ∀ i, defectAt (basis P Z W) i=0 := by
  rintro (_|b)
  · change P*Pᴴ-P=0
    rw [h.proj.hermitian,h.proj.idem,sub_self]
  · cases b with
    | false => exact sub_eq_zero.mpr (Unitary.mem_iff.mp h.move).1
    | true => exact sub_eq_zero.mpr (Unitary.mem_iff.mp h.read).1

theorem in_core (h : Registers F P Z W) : ∀ i, InBox F (basis P Z W i) := by
  rintro (_|b)
  · exact .proj h.proj h.fieldP
  · cases b with
    | false => exact .of_unit h.move h.fieldZ
    | true => exact .of_unit h.read h.fieldV

theorem in_look (h : ∀ i, InBox F (g i)) (j : ℕ) : InBox F (look g j) := by
  have hz := (h keyZ).pow j
  exact ((h keyP).mul ((hz.adj.mul (h keyV).lens).mul hz)).mul (h keyP)

theorem in_answers (h : ∀ i, InBox F (g i)) (l : List ℕ) :
    InBox F (massAt l * sumOf g l) := by
  induction l with
  | nil =>
    simp only [sumOf,List.map_nil,List.sum_nil,mul_zero]
    exact .zero _
  | cons j l ih =>
    rw [← add_to_avg]
    exact ih.mid ((InBox.dyadic _ _ l.length).mul (in_look h j))

end BoundaryDomains.Controller
