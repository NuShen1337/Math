import Statement.Inverse.Paths.SignsData
import Theoretical.Inverse.Averages.GateEval
import Theoretical.Foundations.Reader.AxisTransport

/-! # Products of signed letters in the original word order -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable {X : Table V m}

theorem sign_atom (X : Table V m) (a : Atom V) :
    a.read X = Reader.flip (negative a) (bare X a) := by
  induction a with
  | one => rw [atom_one]; rfl
  | var v => rfl
  | rev v => rfl
  | neg a ih =>
    have h : bare X (.neg a) = bare X a := by
      simp only [bare,source,reverse]
      cases source a <;> rfl
    rw [atom_neg,ih,h,negative]
    cases negative a <;> simp [Reader.flip]

theorem parity_mul (s t : Bool) (U Y : Square m) :
    Reader.flip s U * Reader.flip t Y = Reader.flip (s ^^ t) (U*Y) := by
  cases s <;> cases t <;> simp [Reader.flip]

theorem sign_product (X : Table V m) (w : List (Atom V)) :
    signedProduct X w = Reader.flip (parity w) (product X w) := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    change a.read X * signedProduct X l = Reader.flip (negative a ^^ parity l)
      (bare X a * product X l)
    rw [sign_atom,ih,parity_mul]

theorem bare_unitary (h : Feasible F X) (a : Atom V) : bare X a ∈ unitary (Square m) := by
  unfold bare
  cases source a with
  | none => exact one_mem _
  | some v =>
    simp only
    split
    · rw [Unitary.mem_iff,← star_eq_conjTranspose,star_star]
      exact ⟨(h v).1.2,(h v).1.1⟩
    · exact (h v).1

theorem product_unitary (h : Feasible F X) (w : List (Atom V)) :
    product X w ∈ unitary (Square m) := by
  induction w with
  | nil => exact one_mem _
  | cons a l ih => exact mul_mem (bare_unitary h a) ih

theorem signed_unitary (s : Bool) : Reader.flip s (1 : Square m) ∈ unitary (Square m) := by
  rw [Unitary.mem_iff]
  cases s <;> simp [Reader.flip]

end BoundaryDomains.Compiler
