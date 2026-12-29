import Theoretical.Foundations.Attained.SignTransport

/-! # Lexicographic order and legal flip blocks under relabeling -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [LinearOrder V] [LinearOrder W]
  {R : Signs V} {S : Signs W} {g : Word V → Bool} {h : Word W → Bool} {e : V ≃o W}

theorem coordinate_order (e : V ≃o W) (x y : Word W) :
    toLex (x ∘ e) < toLex (y ∘ e) ↔ toLex x < toLex y := by
  constructor
  · rintro ⟨i,hi,hxy⟩
    refine ⟨e i,?_,hxy⟩
    intro k hk
    obtain ⟨j,rfl⟩ := e.surjective k
    exact hi j (e.lt_iff_lt.mp hk)
  · rintro ⟨k,hk,hxy⟩
    obtain ⟨i,rfl⟩ := e.surjective k
    exact ⟨i,fun j hj => hk _ (e.lt_iff_lt.mpr hj),hxy⟩

theorem Aligned.legal (u : Aligned e R S g h) (B : Flip S h) :
    Legal R g (B.val.1 ∘ e,B.val.2 ∘ e) := by
  have hz : g (fun _ => false) = h (fun _ => false) := u.eval (fun _ => false)
  exact ⟨(coordinate_order e _ _).mpr B.property.1,
    (u.compatible _ _).mpr B.property.2.1,by rw [u.eval,hz]; exact B.property.2.2.1,
    by rw [u.eval,hz]; exact B.property.2.2.2⟩

end BoundaryDomains.Attained
