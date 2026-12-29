import Theoretical.Bounds.Signs.SignChoice
import Theoretical.Bounds.Signs.CodeLength

/-! # A simultaneous code for a finite vertex set by successive selection -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable [Fintype V]

theorem sign_family (hu : 0 < u)
    (h : 2*(Fintype.card V:ℝ) < Real.exp (L*(u^2/2))) (S : Finset V) :
    ∃ g : V → Word L, ∀ v ∈ S, ∀ w ∈ S, v ≠ w → |correlation (g v) (g w)| < (L:ℝ)*u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => false,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨y,hy⟩ := fresh_word S g hu (lt_of_le_of_lt (by
      gcongr
      exact Finset.card_le_univ S) h)
    refine ⟨Function.update g a y,fun v hv w hw hvw => ?_⟩
    rcases mem_insert.mp hv with rfl|hvs
    · have hw' := (mem_insert.mp hw).resolve_left (Ne.symm hvw)
      rw [Function.update_self,Function.update_of_ne (Ne.symm hvw),correlation_swap]
      exact hy w hw'
    have hv' : v ≠ a := fun he => ha (he ▸ hvs)
    rw [Function.update_of_ne hv']
    rcases mem_insert.mp hw with rfl|hws
    · rw [Function.update_self]
      exact hy v hvs
    have hw' : w ≠ a := fun he => ha (he ▸ hws)
    rw [Function.update_of_ne hw']
    exact hg v hvs w hws hvw

theorem code (V : Type) [Fintype V] (hu : 0 < u) :
    ∃ g : V → Word (width (Fintype.card V) u), ∀ v w, v ≠ w →
      |correlation (g v) (g w)| < (width (Fintype.card V) u:ℝ)*u := by
  obtain ⟨g,hg⟩ := sign_family hu (width_room (Fintype.card V) hu) (univ : Finset V)
  exact ⟨g,fun v w => hg v (mem_univ _) w (mem_univ _)⟩

end BoundaryDomains.Bounds.Anchor
