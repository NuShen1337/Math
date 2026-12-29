import Statement.Foundations.FiniteTestPrinting.BlockInput
import Theoretical.Foundations.FiniteTestLoops.WordTable

/-! # Equality and iteration on a variable finite list of blocks -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template
open scoped Classical

variable {A B W I : Type} {V J : A → Type} [∀ a, Fintype (J a)]
  {S : Frame B} {f : B → A} {x y u v : B → ℕ}

variable {C : BlockInput A V J W} (h : Legible C) (hf : Pull (base C.word) S f)
  (hx : Quick S x) (hy : Quick S y) (r : I → Row W)

theorem at_index (C : BlockInput A V J W) (a : A) (j : J a) :
    C.read a ((C.index a) j).val = j := by
  unfold BlockInput.read
  apply (C.index a).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))

include h hf hx hy

theorem Legible.same_index :
    Test S (fun b => C.read (f b) (x b) = C.read (f b) (y b)) := by
  let hn := h.1.comp hf
  apply ((hx.mod hn).eq (hy.mod hn)).ext
  intro b
  rw [BlockInput.read,BlockInput.read,Equiv.apply_eq_iff_eq,Fin.ext_iff]

theorem Legible.matches (w z : W) :
    Test S (fun b => (C.plan (f b)).wire (C.read (f b) (x b)) w =
      (C.plan (f b)).wire (C.read (f b) (y b)) z) :=
  (h.2 w z).comp ((hf.pair hx).pair hy)

end BoundaryDomains.Bounded
