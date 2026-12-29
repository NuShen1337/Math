import Theoretical.Inverse.Processor.EmitRead
import Theoretical.Inverse.Processor.RegisterRanks

/-! # One correction at the start fixes all three registers -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable [Algebra ℂ R] {f : ℕ → Op V} {g : Core → R} {Z' : ℕ → Bus V → R}

theorem Costs.initial (h : Costs D f x Z') (hc : Payment.Closed D S) (hr : Repairs D S)
    (he : ∀ i, Z' n i ∈ S) (hb : (f n).begins=true) :
    ∃ g : Core → R, Valid S g ∧
      ∀ i, D.Close (growth n*x) (dataAt (Z' n) i) (walk f n g 0 i) := by
  have ha (i) := h n (.inl i)
  simp only [eval_core] at ha
  obtain ⟨g,hg,ht⟩ := restore_core hc hr (fun i => he (some (.inl i))) ha
  refine ⟨g,hg,?_⟩
  rintro (i|i)
  · exact ht i
  · have hv := h n (.inr (.inl i))
    rw [eval_init _ _ _ _ hb] at hv
    exact hv

end BoundaryDomains.Controller
