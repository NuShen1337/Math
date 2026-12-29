import Theoretical.Foundations.FiniteTestPatterns.ChooseLegible
import Paper.Foundations.FiniteTestAssembly.AssemblyPrinter
import Paper.Foundations.FiniteTestPatterns.ChosenTrace
import Theoretical.Foundations.FiniteTestPatterns.PinMatrices
import Theoretical.Foundations.FiniteTestPatterns.SelectModel

/-! # The order, score and tracial guarantees for one chosen equation per block -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

open Effective Filter
open FiniteTest hiding Test

set_option synthInstance.maxSize 2048

theorem pattern_printer [∀ a, Fintype (V a)] [Fintype I] [Fintype W]
    (C : BlockInput A V J W) (h : Legible C) (L : I → Expr W)
    (c : ∀ a, J a → Option I)
    (hc : Known (extend (base C.word)) (fun x => c x.1 (C.read x.1 x.2))) :
    ∃ g : A → Graph, Transduces C.word (fun a => graphCode (g a)) ∧
      ∀ a, ∃ q : ℕ, (g a).n = 11*q ∧
        (∀ F d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/32768 → optimum F (g a).G.Adj d z ≤ q) ∧
        (∀ m, 0 < m → HasModel .complex (requested (C.plan a) L (c a)) m →
          optimum .complex (g a).G.Adj (11*m) 0 = q) ∧
        (∀ F, F = .real ∨ F = .complex → ∀ d, 0 < d → q ≤ optimum F (g a).G.Adj d 0 →
          ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (requested (C.plan a) L (c a)) m) ∧
        (q ≤ soft .complex (g a).G.Adj → ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
          ∃ X : V a → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
            ∀ j, Tracial.polynomial X (requested (C.plan a) L (c a) j) = 0) := by
  obtain ⟨g,hg,he⟩ := assembly_printer (C.switches c) (h.switches hc) (gated L)
  refine ⟨g,hg,fun a => ?_⟩
  obtain ⟨q,hn,hb,hw,hr,ht⟩ := he a
  refine ⟨q,hn,hb,?_,?_,?_⟩
  · exact fun m hm hs => hw m hm (gate_solution _ _ _ hs)
  · intro F hF d hd hs
    obtain ⟨m,hm,h₁,h₂⟩ := hr F hF d hd hs
    exact ⟨m,hm,h₁,selected_model _ _ _ h₂⟩
  · intro hs w hf
    obtain ⟨X,hx,he⟩ := ht hs w hf
    exact ⟨X ∘ Sum.inl,fun _ => hx _,selected_trace _ _ _ w X he⟩

end BoundaryDomains.Bounded
