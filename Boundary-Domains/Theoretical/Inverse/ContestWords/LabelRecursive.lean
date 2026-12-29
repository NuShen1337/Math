import Statement.Inverse.CounterCode.PhraseData

/-! # A primitive recursive word inserting a single label -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem label_primitive : Primrec takeLabel := by
  have he : Primrec (fun i => List.replicate i Action.incX) := by
    refine (Primrec.list_map Primrec.list_range
      (Primrec.const Action.incX).to₂).of_eq ?_
    intro i
    simp
  refine (Primrec.list_append.comp (Primrec.list_append.comp
    (.const [Action.clear]) he) (.const [Action.take])).of_eq ?_
  intro i
  simp [takeLabel,digits]

end BoundaryDomains.Counter
