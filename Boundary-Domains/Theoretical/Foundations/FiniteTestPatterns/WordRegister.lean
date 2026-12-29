import Theoretical.Foundations.FiniteTestPatterns.HeaderNumbers

/-! # Testing a chosen variable using the word and two computed offsets -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

variable {f : A → BoundedList I W}

theorem address_known (hf : Pull (base (listInput I W).word) S f)
    (hx : Quick S x) (hy : Quick S y) :
    Quick S (fun a => (f a).address (x a) (y a)) := by
  let hc := count_known.comp hf
  exact (hc.succ.add (vars_known.comp hf).succ).add
    (((width_known.comp hf).mul (hx.mod hc)).add hy)

theorem reads_one (hf : Pull (base (listInput I W).word) S f)
    (hx : Quick S x) (hy : Quick S y) :
    Test S (fun a => (f a).tape[(f a).address (x a) (y a)]? = some true) := by
  apply (word_true (address_known hf hx hy)).ext
  intro a
  rw [← hf.1 a]
  rfl

theorem reads_wire (hf : Pull (base (listInput I W).word) S f)
    (hx : Quick S x) (hy : Quick S y) (w : W) :
    Test S (fun a => (f a).tape[(f a).address (x a) ((f a).port w (y a))]? = some true) :=
  reads_one hf hx ((Quick.const _).add (hy.add ((vars_known.comp hf).mul (Quick.const _))))

end BoundaryDomains.Bounded
