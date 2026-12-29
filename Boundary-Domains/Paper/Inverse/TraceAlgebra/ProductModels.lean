import Paper.Inverse.TraceAlgebra.SupportFormula
import Theoretical.Inverse.Programs.HSModel

/-! # Unitary solutions are exactly the finite systems with HS models -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

theorem positive_trace (w : Ultrafilter ℕ) (X : Product w) :
    0 ≤ (tau w (star X * X)).re := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  exact ge_of_tendsto (trace_square_limit w A) (Eventually.of_forall fun n => hs_nonneg _)

theorem Supports.trace_nonneg {w : Ultrafilter ℕ} {A P : Product w}
    (h : Supports A P) : 0 ≤ (tau w P).re := by
  have hf := positive_trace w P
  rwa [h.1,h.2.1] at hf

theorem Supports.zero_of_trace {w : Ultrafilter ℕ} {A P : Product w}
    (h : Supports A P) (ht : (tau w P).re = 0) : A = 0 := by
  have hp := (faithful w P).mp (by rw [h.1,h.2.1,ht])
  simpa only [hp,mul_zero] using h.2.2.1.symm

theorem support_zero (ω : Filter ℕ) : Supports (0 : Product ω) 0 := by
  exact ⟨star_zero _,zero_mul _,zero_mul _,fun _ _ => zero_mul _⟩

theorem tau_zero (w : Ultrafilter ℕ) : tau w 0 = 0 := by
  have h := tau_add w 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

variable [Fintype J]

theorem equations_iff (L : J → Expr V) (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    Nonempty (HSModel .complex L) ↔
      ∃ X : V → Product w, (∀ v, X v ∈ unitary (Product w)) ∧
        ∀ i, polynomial X (L i) = 0 := by
  rw [← limiting_iff_model]
  have h := support_formula L w hw
  constructor
  · intro hz
    obtain ⟨X,P,hx,hp,hs⟩ := h.1
    rw [hz] at hs
    have h₀ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hp i).trace_nonneg).mp hs
    exact ⟨X,hx,fun i => (hp i).zero_of_trace (h₀ i (Finset.mem_univ i))⟩
  · rintro ⟨X,hx,he⟩
    apply le_antisymm _ ((best_nonneg _ _ _).trans (best_le_limiting _ _ one_pos))
    apply h.2
    refine ⟨X,fun _ => 0,hx,fun i => ?_,by simp [tau_zero]⟩
    rw [he]
    exact support_zero _

end BoundaryDomains.Tracial
