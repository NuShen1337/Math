import Theoretical.Inverse.KernelDecision.KernelVectors
import Paper.Inverse.FreeFrame.KernelWitness

/-! # The finite family of polynomial tests for arbitrary complex Hilbert spaces -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem kernel_reduction (c : Packet) :
    (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (U : Operators (Fin (vars c)) E) (x : E), x ≠ 0 ∧
        ∀ i, evaluate U x (system c i) = 0) ↔
      ∃ d ≤ bound c, 0 < d ∧ ZeroExists (test c d) := by
  constructor
  · rintro ⟨E,_,_,U,x,hx,h⟩
    obtain ⟨d,hd,hb,hv⟩ := finite_witness (system c) (degree_bound c) U hx h
    refine ⟨d,?_,hd,(vector_test c hd).mpr hv⟩
    simpa only [bound,Fintype.card_fin] using hb
  · rintro ⟨d,_,hd,h⟩
    exact ⟨Vec d,inferInstance,inferInstance,(vector_test c hd).mp h⟩

end BoundaryDomains.KernelDecision
