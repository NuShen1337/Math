import Theoretical.Foundations.FiniteTestFormula.WordProducts
import Theoretical.Foundations.FiniteTestFormula.WordInputs

/-! # Matrix product and adjoint as fixed expressions -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

variable {U V : A → ArrayExpr}

theorem ArrayPrint.const (W : ArrayExpr) : ArrayPrint S (fun _ => W) :=
  fun i j => ⟨Writes.literal (W i j).1,Writes.literal (W i j).2⟩

theorem ArrayPrint.adjoint (hu : ArrayPrint S U) :
    ArrayPrint S (fun a => adj (U a)) :=
  fun i j => (hu j i).conjugate

theorem ArrayPrint.add (hu : ArrayPrint S U) (hv : ArrayPrint S V) :
    ArrayPrint S (fun a => plus (U a) (V a)) :=
  fun i j => (hu i j).add (hv i j)

theorem ArrayPrint.mul (d : ℕ) (hu : ArrayPrint S U) (hv : ArrayPrint S V) :
    ArrayPrint S (fun a => times d (U a) (V a)) := by
  intro i j
  exact component_sum d (g := fun a r => prod (U a i r) (V a r j))
    (fun r => (hu i r).mul (hv r j))

end BoundaryDomains.Bounded
