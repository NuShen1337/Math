import Theoretical.Foundations.FiniteTestPrinting.LocationTest

/-! # Equality of arbitrary candidates decoded by division -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

set_option synthInstance.maxSize 2048

variable [Fintype I] [Fintype W]

include h hf hx hy

theorem Legible.same_vertex : Test S (fun d =>
    C.vertex r (f d) (x d) = C.vertex r (f d) (y d)) := by
  let a := hx.div (Quick.const (Fintype.card (Address r)))
  let b := hy.div (Quick.const (Fintype.card (Address r)))
  let n := h.1.comp hf
  let l := fun (i : B → ℕ) (z : Address r) (d : B) =>
    Template.location (C.plan (f d)) r (C.read (f d) (i d))
      (shade I (J (f d)) (i d / Fintype.card (J (f d)))) z
  let xx := fun d => x d / Fintype.card (Address r)
  let yy := fun d => y d / Fintype.card (Address r)
  exact ((letter_known r hx).pair (letter_known r hy)).branch
    (r := fun z d => l xx z.1 d = l yy z.2 d)
    (fun z => h.location hf a b r (a.div n) (b.div n) z.1 z.2)

end BoundaryDomains.Bounded
