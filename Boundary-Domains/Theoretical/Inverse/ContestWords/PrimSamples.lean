import Theoretical.Inverse.ContestWords.LabelRecursive

/-! # Primitive recursive assembly of all labels in a question -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem samples_primitive : Primrec samples := by
  exact Primrec.list_append.comp (Primrec.const [Action.reset])
    (Primrec.list_flatMap Primrec.list_reverse (label_primitive.comp Primrec.snd).to₂)

theorem question_primitive : Primrec (fun l => phrase (Request.question l)) := by
  exact Primrec.list_append.comp samples_primitive (.const [Action.question])

end BoundaryDomains.Counter
