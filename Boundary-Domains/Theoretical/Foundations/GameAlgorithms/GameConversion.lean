import Theoretical.Foundations.GameAlgorithms.GameCodes
import Statement.Foundations.GameCoding.GamePrinting
import Theoretical.Foundations.Oracle.RatRules

/-! # Extending finite input algorithms to total table printers -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation

variable {H : Games}

theorem GameAlgorithm.printed (h : GameAlgorithm H) : PrintedGames H := by
  obtain ⟨hq,hn,⟨a,b,ha,hb,hw⟩,c,hc,hr⟩ := h
  have hq' : Run Zero H.questions := .of_computable hq
  have hn' : Run Zero H.answers := .of_computable hn
  refine ⟨hq',hn',?_,?_⟩
  · have hi : Run Zero (@id (ℕ × ℕ × ℕ)) := .id
    have h₁ := hi.right.left.nlt (hq'.comp hi.left)
    have h₂ := hi.right.right.nlt (hq'.comp hi.left)
    have h₃ := (triple_computation ha).toRat.qdiv
      ((triple_computation hb).toRat.qadd (.const 1))
    refine ((h₁.and h₂).ite h₃ (.const 0)).ext ?_
    rintro ⟨e,i,j⟩
    change (if i < H.questions e ∧ j < H.questions e then
      (a (e,i,j) : ℚ)/(b (e,i,j)+1:ℚ) else 0) = _
    by_cases h₄ : i < H.questions e
    · by_cases h₅ : j < H.questions e
      · simpa only [Games.weight,h₄,h₅,↓reduceDIte,↓reduceIte,and_self] using
          (hw e ⟨i,h₄⟩ ⟨j,h₅⟩).symm
      · simp [Games.weight,h₄,h₅]
    · simp [Games.weight,h₄]
  · have hi : Run Zero (@id (ℕ × ℕ × ℕ × ℕ × ℕ)) := .id
    have h₁ := hi.right.left.nlt (hq'.comp hi.left)
    have h₂ := hi.right.right.left.nlt (hq'.comp hi.left)
    have h₃ := hi.right.right.right.left.nlt (hn'.comp hi.left)
    have h₄ := hi.right.right.right.right.nlt (hn'.comp hi.left)
    have h₅ := (five_computation hc).neqNat (.const 0)
    refine (h₁.and (h₂.and (h₃.and (h₄.and h₅)))).ext ?_
    rintro ⟨e,i,j,u,v⟩
    constructor
    · rintro ⟨p,q,s,t,hc'⟩
      exact ⟨p,q,s,t,(hr e ⟨i,p⟩ ⟨j,q⟩ ⟨u,s⟩ ⟨v,t⟩).mpr hc'⟩
    · rintro ⟨p,q,s,t,hc'⟩
      exact ⟨p,q,s,t,(hr e ⟨i,p⟩ ⟨j,q⟩ ⟨u,s⟩ ⟨v,t⟩).mp hc'⟩

end BoundaryDomains.Effective
