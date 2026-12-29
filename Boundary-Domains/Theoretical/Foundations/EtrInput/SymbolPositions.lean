import Theoretical.Foundations.EtrInput.FormulaRead
import Theoretical.Foundations.EtrInput.LocateRecords

/-! # Computing positions with no supplied parse tree -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem quick_symbol (hi : Quick S i) :
    Quick S (fun a => endSymbol (S a).word (i a)) := by
  have ht := tag_at hi
  have hb := hi.add (.const 2)
  exact (ht.eq (.const 0)).ite (quick_unaries hb 6)
    ((ht.eq (.const 1)).ite (quick_fields hb 3) hb)

theorem emit_symbol (hi : Quick S i) :
    Emit S (fun a => tokenImage (S a).word (i a)) := by
  have hk := quick_symbol hi
  have hb := hi.add (.const 2)
  exact Emit.ite ((tag_at hi).eq (.const 0))
    ((Emit.literal [false,false]).append (emit_field (emit_slice hb (hk.sub hb))))
    (emit_slice hi (hk.sub hi))

theorem token_position :
    Quick (extend (base expressionCode)) (fun a => start oldWord [] (tokens a.1) a.2) := by
  exact locate (S := extend (base expressionCode)) (h := fun _ => [])
    (s := fun a => tokens a.1)
    (fun a => (original a.1).trans (List.nil_append _).symm) token_length end_token
    (.const 0) Quick.index (quick_symbol Quick.index)

end BoundaryDomains.EtrInput
