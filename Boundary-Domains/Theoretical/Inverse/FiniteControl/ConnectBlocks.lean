import Statement.Inverse.CounterCode.JourneyData

/-! # Extending paths across a change of control states -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {Q V : Type} {f : Net Q} {g : Net V} {x y z : Q} {l l' : List Mark}

theorem Journey.append (h : Journey f x s y t l) (h' : Journey f y t z u l') :
    Journey f x s z u (l++l') := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem Journey.lift (h : Journey f x s y t l) (j : Q → V)
    (he : ∀ x i, f x=some i → g (j x)=some (i.relabel j)) :
    Journey g (j x) s (j y) t l := by
  induction h with
  | nil => exact .nil _ _
  | cons hi _ ih => exact .cons (he _ _ hi) ih

theorem Walk.lift (h : Walk f x s y t n w) (j : Q → V)
    (he : ∀ x i, f x=some i → g (j x)=some (i.relabel j)) :
    Walk g (j x) s (j y) t n w := by
  obtain ⟨l,hl,hn,hw⟩ := h
  exact ⟨l,hl.lift j he,hn,hw⟩

theorem Walk.append (h : Walk f x s y t n w) (h' : Walk f y t z u m w') :
    Walk f x s z u (n+m) (w++w') := by
  obtain ⟨l,hl,hn,hw⟩ := h
  obtain ⟨l',hl',hm,hw'⟩ := h'
  refine ⟨l++l',?_,by simp [hn,hm],by simp [hw,hw']⟩
  rw [List.map_append]
  exact hl.append hl'

end BoundaryDomains.Counter
