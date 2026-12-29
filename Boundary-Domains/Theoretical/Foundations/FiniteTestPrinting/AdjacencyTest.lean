import Theoretical.Foundations.FiniteTestIncidence.PatternAdjacency
import Theoretical.Foundations.FiniteTestPrinting.NameTest

/-! # Search for a block responsible for a given pair of adjacent names -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

variable [Fintype I] [Fintype W]

include h hf hx hy

theorem Legible.edge (w v : ∀ d, Fin (primaryWeight (J (f d) × I))) (a b : Address r) :
    Test S (fun d => globalEdge (batch (C.plan (f d)) r)
      (Template.location (C.plan (f d)) r (C.read (f d) (x d)) (w d) a)
      (Template.location (C.plan (f d)) r (C.read (f d) (y d)) (v d) b)) := by
  let p := fun d (l : J (f d)) =>
    ∃ t z, sharpEdge r t z ∧
      liftName (C.plan (f d)) r l t =
        liftName (C.plan (f d)) r (C.read (f d) (x d)) (localName r a) ∧
      liftName (C.plan (f d)) r l z =
        liftName (C.plan (f d)) r (C.read (f d) (y d)) (localName r b)
  have hp : Test (extend S) (fun d => p d.1 (C.read (f d.1) d.2)) := by
    dsimp only [p]
    apply Test.fixed
    intro t
    apply Test.fixed
    intro z
    have he : Test (extend S) (fun _ => sharpEdge r t z) :=
      (Test.bool (decide (sharpEdge r t z))).ext (fun _ => by simp)
    exact he.and ((h.name (hf.comp Pull.up) Quick.index hx.up r t (localName r a)).and
      (h.name (hf.comp Pull.up) Quick.index hy.up r z (localName r b)))
  apply ((h.1.comp hf).ex_lt hp).ext
  intro d
  rw [local_edge]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨_,hi⟩
  · rintro ⟨l,hl⟩
    refine ⟨((C.index (f d)) l).val,Fin.isLt _,?_⟩
    rw [at_index]
    exact hl

end BoundaryDomains.Bounded
