import Theoretical.Foundations.TapeComposition.OneMachine
import Mathlib.Data.Fintype.Sigma

/-! # A common finite alphabet for all tagged stack symbols -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

open FiniteTest

theorem finite_domains (M : FinTM2) (h : ∀ i, Finite (M.Γ i)) :
    Finite M.K ∧ Finite M.Λ ∧ Finite M.σ ∧
      ∃ n : ℕ, Nonempty ((Σ i, M.Γ i) ≃ Fin n) := by
  let _ := M.kFin
  let _ := M.ΛFin
  let _ := M.σFin
  let _ : ∀ i, Fintype (M.Γ i) := fun i => Fintype.ofFinite (M.Γ i)
  exact ⟨inferInstance,inferInstance,inferInstance,_,⟨Fintype.equivFin _⟩⟩

theorem collapse_certificate {P Q : Problem} (h : ReducesWithFiniteStacks P Q) :
    ∃ f : P.Input → Q.Input, (∀ x, P.yes x ↔ Q.yes (f x)) ∧
      ∃ M : TM2ComputableInPolyTime P.write Q.write f,
        Finite M.tm.K ∧ Finite M.tm.Λ ∧ Finite M.tm.σ ∧
        (∃ n : ℕ, Nonempty ((Σ i, M.tm.Γ i) ≃ Fin n)) ∧
        ∀ x, (Q.write (f x)).length ≤ (lengthBudget M.tm M.time).eval (P.write x).length := by
  obtain ⟨f,⟨M,hm⟩,hf⟩ := collapse h
  obtain ⟨hk,hl,hs,ha⟩ := finite_domains M.tm hm
  exact ⟨f,hf,M,hk,hl,hs,ha,output_length M⟩

end BoundaryDomains.FiniteTape
