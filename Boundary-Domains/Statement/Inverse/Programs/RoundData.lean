import Statement.Foundations.Experiments.Definitions

/-! # Matrices for carrying a fractional trace along a path -/

noncomputable section
namespace BoundaryDomains.Rounding

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {A B C D E : Square d} {x y t u : ℝ}

def head (d : ℕ) : Square (d+1) := single 0 0 1

def shift (d : ℕ) : Block ℂ (d+1) d :=
  Matrix.of fun i j => if i = j.succ then 1 else 0

def push (d : ℕ) : Square d →ₗ[ℝ] Square (d+1) where
  toFun M := shift d * M * (shift d)ᴴ
  map_add' M N := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' r M := by simp [Matrix.mul_smul,Matrix.smul_mul]

def edge (d : ℕ) (a b : ℝ) : Block ℂ (d+2) 1 :=
  Matrix.of fun i _ => if i = 0 then a else if i = (0 : Fin (d+1)).succ then b else 0

def line (d : ℕ) (a b : ℝ) : Square (d+2) := edge d a b * (edge d a b)ᴴ

def diagReal (x : Fin d → ℝ) : Square d := diagonal (fun i => (x i : ℂ))

def Effect (A : Square d) : Prop := A.PosSemidef ∧ (1-A).PosSemidef

end BoundaryDomains.Rounding
