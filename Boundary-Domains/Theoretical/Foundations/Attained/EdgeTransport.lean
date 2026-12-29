import Theoretical.Foundations.Attained.BeforeTransport

/-! # Transporting complement edges on pairs -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [LinearOrder V] [LinearOrder W]
  {R : Signs V} {S : Signs W} {g : Word V → Bool} {h : Word W → Bool} {e : V ≃o W}

theorem Aligned.complement (u : Aligned e R S g h) :
    Nonempty ((conflict S h)ᶜ →g (conflict R g)ᶜ) := by
  refine ⟨⟨fun b => ⟨_,u.legal b⟩,?_⟩⟩
  intro B C hBC
  obtain ⟨hne,hn⟩ := ((conflict S h).compl_adj B C).mp hBC
  refine ((conflict R g).compl_adj _ _).mpr ⟨u.injective.ne hne,fun bad => ?_⟩
  exact hn ⟨hne,fun h => bad.2.1 ((u.before B C).mpr h),
    fun h => bad.2.2 ((u.before C B).mpr h)⟩

end BoundaryDomains.Attained
