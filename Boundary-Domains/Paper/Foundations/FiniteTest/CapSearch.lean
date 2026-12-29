import Paper.Foundations.RealInput.OrdinaryDecision
import Theoretical.Foundations.FiniteTest.GridSearch
import Paper.Foundations.FiniteTest.RealFeasibility

/-! # An effective attaining order and exact value of a capped problem -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem cap_search (h : RealInput.Ordinary) (real : Bool) :
    ∃ f : Order → ℕ × ℚ, Run Zero f ∧
      ∀ (T : Graph) (k : ℕ) (z : ℚ), 0 < k → 0 ≤ z →
        0 < (f (T,k,z)).1 ∧ (f (T,k,z)).1 ≤ k ∧
        ((f (T,k,z)).2 : ℝ) = optimum (field real) T.G.Adj (f (T,k,z)).1 z ∧
        ((f (T,k,z)).2 : ℝ) = capped (field real) T.G.Adj k z := by
  obtain ⟨f,hf,he⟩ := finite_search (RealInput.real_decision h) real
  let scoreAt (p : Order × ℕ) := f (p.1.1,p.2,p.1.2.2)
  have hS : Run Zero scoreAt := hf.comp (Run.fst.left.pair (Run.snd.pair Run.fst.right.right))
  have hk : Run Zero (fun p : Order × ℕ => p.1.2.1) := Run.fst.right.left
  have hz : Run Zero (fun p : Order × ℕ => p.1.2.2) := Run.fst.right.right
  have hd : Run Zero (@Prod.snd Order ℕ) := Run.snd
  have hall : Computes Zero (fun p : Order × ℕ => ∀ j ≤ p.1.2.1, 0 < j →
      scoreAt (p.1,j) ≤ scoreAt p) :=
    (((Run.const 0).nlt Run.snd).imp
      ((hS.comp (Run.fst.left.pair Run.snd)).qle (hS.comp Run.fst))).all_le hk
  have hc := (((Run.const 0).nlt hk).and ((Run.const 0).qle hz)).imp
    (((Run.const 0).nlt hd).and ((hd.nle hk).and hall))
  have ha (p : Order) : ∃ i, 0 < p.2.1 ∧ 0 ≤ p.2.2 →
      0 < i ∧ i ≤ p.2.1 ∧ ∀ j ≤ p.2.1, 0 < j → scoreAt (p,j) ≤ scoreAt (p,i) := by
    by_cases hv : 0 < p.2.1 ∧ 0 ≤ p.2.2
    · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.Icc 1 p.2.1)
        (fun i => scoreAt (p,i)) ⟨p.2.1,Finset.mem_Icc.mpr ⟨hv.1,le_rfl⟩⟩
      exact ⟨i,fun _ => ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,
        fun j hu hl => hm j (Finset.mem_Icc.mpr ⟨hl,hu⟩)⟩⟩
    · exact ⟨0,fun h => (hv h).elim⟩
  obtain ⟨i,hi,hm⟩ := hc.select ha
  refine ⟨_,hi.pair (hS.comp (Run.id.pair hi)),fun T k z h₁ h₂ => ?_⟩
  obtain ⟨hl,hu,hh⟩ := hm (T,k,z) ⟨h₁,h₂⟩
  have hs := he T _ z hl h₂
  refine ⟨hl,hu,hs,hs.trans ?_⟩
  refine (optimum_le_capped _ _ (by exact_mod_cast h₂) hl hu).antisymm
    (capped_le h₁ fun j hj hj' => ?_)
  rw [← he T j z hj h₂,← hs]
  exact_mod_cast hh j hj' hj

end BoundaryDomains.FiniteTest
