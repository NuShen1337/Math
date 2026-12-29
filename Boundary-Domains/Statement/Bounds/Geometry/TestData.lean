import Statement.Bounds.Geometry.Definitions
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.Matrix.Order

/-! # Real-linear tests on one Gram matrix with variable block widths -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {V : Type} {r : V → ℕ} {T : Finset (V × V)}

def columns (e : (Σ v, Fin (r v)) ≃ Fin n) (X : Frames K d r) : Block K d n :=
  Matrix.of fun i j => X (e.symm j).1 i (e.symm j).2

def splitColumns (e : (Σ v, Fin (r v)) ≃ Fin n) (Y : Block K m n) : Frames K m r :=
  fun v => Y.submatrix id fun i => e ⟨v,i⟩

def block (K : Type) [RCLike K] (e : (Σ v, Fin (r v)) ≃ Fin n) (v w : V) :
    Block K n n →ₗ[ℝ] Block K (r v) (r w) where
  toFun A := A.submatrix (fun i => e ⟨v,i⟩) (fun j => e ⟨w,j⟩)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def edges (K : Type) [RCLike K] (e : (Σ v, Fin (r v)) ≃ Fin n) (T : Finset (V × V)) :
    Block K n n →ₗ[ℝ] ((a : T) → Block K (r a.val.1) (r a.val.2)) :=
  LinearMap.pi fun a => block K e a.val.1 a.val.2

def realPart (m : ℕ) : Block ℝ m m →ₗ[ℝ] (Sym2 (Fin m) → ℝ) where
  toFun A := Sym2.lift ⟨fun i j => A i j + A j i,fun _ _ => add_comm _ _⟩
  map_add' A B := by
    funext p
    induction p with
    | _ i j => simp [Sym2.lift_mk]; ring
  map_smul' c A := by
    funext p
    induction p with
    | _ i j => simp [Sym2.lift_mk,mul_add]

def complexPart (m : ℕ) : Square m →ₗ[ℝ] Block ℝ m m where
  toFun A := Matrix.of fun i j => (A i j).re + (A i j).im
  map_add' A B := by ext; simp; ring
  map_smul' c A := by ext; simp [mul_add]

end BoundaryDomains.Bounds.Reduction
