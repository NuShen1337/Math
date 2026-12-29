import Theoretical.Foundations.EtrInput.NameWords
import Theoretical.Foundations.EtrInput.ScanAddress

/-! # Finding an index by comparing bits of names -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

variable {p : A → Rows} {u v : A → Bits}

theorem equal_bits (hu : Emit S u) (hv : Emit S v) :
    Test S (fun a => u a = v a) := by
  apply ((hu.1.eq hv.1).and (hu.1.all_lt (hu.2.iff hv.2))).ext
  intro a
  constructor
  · rintro ⟨he,h⟩
    apply List.ext_getElem he
    intro i hi hj
    have hf := h i hi
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at hf
    simpa using hf
  · intro e
    simp [e]

theorem quick_address (hp : Pull (base write) S p) (hu : Emit S u) :
    Quick S (fun a => (address (p a) (u a)).val) := by
  have hj : Pull (base write) (extend (extend S)) (fun z => p z.1.1) :=
    (hp.comp Pull.up).comp Pull.up
  have hc := Quick.index.all_le (equal_bits (read_slot hj Quick.index) hu.up.up).not
  have hn := (Quick.const 3).mul (read_count.comp hp)
  refine (hn.sum (hc.ite (.const 1) (.const 0))).ext ?_
  intro a
  rw [← address_count]

end BoundaryDomains.EtrInput
