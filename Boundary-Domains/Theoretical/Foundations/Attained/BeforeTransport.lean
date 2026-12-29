import Theoretical.Foundations.Attained.LegalTransport

/-! # Incompatibility is invariant under the change of coordinates -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [LinearOrder V] [LinearOrder W]
  {R : Signs V} {S : Signs W} {g : Word V → Bool} {h : Word W → Bool} {e : V ≃o W}

theorem Aligned.before (u : Aligned e R S g h) (B C : Flip S h) :
    Before (R := R) (g := g) ⟨_,u.legal B⟩ ⟨_,u.legal C⟩ ↔ Before B C := by
  simp only [Before,coordinate_order,u.compatible]

theorem Aligned.injective (u : Aligned e R S g h) :
    Function.Injective (fun B : Flip S h => (⟨_,u.legal B⟩ : Flip R g)) := by
  intro B C h
  have hu : B.val.1 ∘ e = C.val.1 ∘ e :=
    congrArg (fun b : Flip R g => b.val.1) h
  have hv : B.val.2 ∘ e = C.val.2 ∘ e :=
    congrArg (fun b : Flip R g => b.val.2) h
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hu j
  · obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hv j

end BoundaryDomains.Attained
