import Paper.Inverse.KernelDecision.KernelReduction
import Theoretical.Inverse.KernelDecision.EmitKernel
import Paper.Foundations.RealInput.OrdinaryDecision

/-! # Uniform decision of the nonzero common-vector problem -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem decide_kernel (h : RealInput.Ordinary) :
    Computes Zero (fun c : Packet =>
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (U : Operators (Fin (vars c)) E) (x : E), x ≠ 0 ∧
          ∀ i, evaluate U x (system c i) = 0) := by
  have hr : Computes Zero ZeroExists := RealInput.real_decision h
  have ht : Computes Zero (fun a : Packet × ℕ => 0 < a.2 ∧ ZeroExists (test a.1 a.2)) :=
    ((Run.const 0).nlt Run.snd).and (hr.comp (emit_test Run.fst Run.snd))
  exact (ht.ex_le (bound_run Run.id)).ext (fun c => (kernel_reduction c).symm)

theorem sample_kernel (c : Packet) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Operators (Fin (vars c)) E)
    {x : E} (hx : x ≠ 0) (h : ∀ i, evaluate U x (system c i) = 0) :
    ∃ d ≤ bound c, 0 < d ∧ ZeroExists (test c d) := by
  obtain ⟨d,hd,hb,hv⟩ := finite_witness (system c) (degree_bound c) U hx h
  exact ⟨d,by simpa only [bound,Fintype.card_fin] using hb,hd,(vector_test c hd).mpr hv⟩

end BoundaryDomains.KernelDecision
