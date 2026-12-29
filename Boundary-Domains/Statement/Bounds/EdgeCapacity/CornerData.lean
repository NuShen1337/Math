import Statement.Bounds.KernelPacking.CapacityData
import Statement.Bounds.Congruence.LocalRing

/-! # The scale, compression and costs measured at physical order -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

def delta (t k : ℕ) : ℝ := (16*(k:ℝ))^2 / (t*(t+1 : ℝ))

def compress (t k : ℕ) (P Q : Square d) : Square d :=
  ((delta t k : ℂ)⁻¹) • (P*Q*P)

def restrictTo (t : ℕ) (A : Block ℂ d s) (M : Square s) : Square d :=
  (t : ℂ)⁻¹ • (A*M*Aᴴ)

def shrink (k : ℕ) (M : Square s) := (k : ℂ)⁻¹ • M

def normalizedSquare (k : ℕ) (M : Square s) := shrink k M * (shrink k M)ᴴ

def rankValue (M : Square d) : ℝ := M.rank / (d : ℝ)

def mass (M : Square d) : ℝ := M.trace.re / d

def coordinate (M : Square d) : Prop := ∃ S : Finset (Fin d), M = mask S

def localized (p : ℕ) (M : Square d) : Prop :=
  ∀ i j, ∃ a : ℝ, Congruence.localAt p a ∧ M i j = a

end BoundaryDomains.Bounds.Capacity
