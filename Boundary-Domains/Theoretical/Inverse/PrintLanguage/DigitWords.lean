import Theoretical.Inverse.PrintLanguage.RecursiveStrings
import Statement.Inverse.CounterCode.CommonRows

/-! # Concatenating computably supplied tests -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem spell_append {f g : A → List Request}
    (hf : Computable (fun a => spell (f a))) (hg : Computable (fun a => spell (g a))) :
    Computable (fun a => spell (f a++g a)) := by
  refine (Computable.list_append.comp hf hg).of_eq ?_
  intro a
  simp [spell]

theorem spell_range {u : A → ℕ} {v : A → ℕ → Request}
    (hu : Computable u) (hv : Computable (fun z : A × ℕ => phrase (v z.1 z.2))) :
    Computable (fun a => spell ((List.range (u a)).map (v a))) := by
  refine (compute_range (v:=fun a i => phrase (v a i)) hu hv).of_eq ?_
  intro a
  simp [spell,List.flatMap_map]

end BoundaryDomains.Counter
