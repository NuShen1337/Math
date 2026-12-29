import Theoretical.Foundations.Attained.EdgeTransport
import Theoretical.Foundations.Alternation.Transfer

/-! # Projective alternation is independent of the numerical slot labels -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [LinearOrder V] [LinearOrder W]
  {R : Signs V} {S : Signs W} {g : Word V → Bool} {h : Word W → Bool} {e : V ≃o W}

theorem Aligned.projective_eq [Fintype V] [Fintype W] (u : Aligned e R S g h)
    (F : Coeff) (d : ℕ) : projective F R g d = projective F S h d := by
  obtain ⟨p⟩ := u.reverse.complement
  obtain ⟨q⟩ := u.complement
  have hz : g (fun _ => false) = h (fun _ => false) := u.eval (fun _ => false)
  have ho : g (fun _ => true) = h (fun _ => true) := u.eval (fun _ => true)
  rw [projective,projective,(three_parameters p q).2.2 F d,hz,ho]

end BoundaryDomains.Attained
