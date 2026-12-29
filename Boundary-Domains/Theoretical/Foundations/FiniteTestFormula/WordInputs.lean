import Theoretical.Foundations.FiniteTestFormula.WordPrefix
import Theoretical.Foundations.FiniteTestFormula.WordTerms

/-! # Coordinate labels and real-imaginary pairs -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem write_key (k : ℕ) (hx : Quick S x) (hy : Quick S y) (i j c : ℕ) :
    Writes S (fun a => Term.coord (k,x a,y a,i,j,c)) := by
  have hu := ((emit_unit (S := S) (.const k)).append (emit_unit hx)).append (emit_unit hy)
  have hv := ((hu.append (emit_unit (.const i))).append (emit_unit (.const j))).append
    (emit_unit (.const c))
  exact (Emit.literal [false,false]).append hv

theorem write_coords (k : ℕ) (hx : Quick S x) (hy : Quick S y) :
    ArrayPrint S (fun a => coords k (x a) (y a)) := by
  intro i j
  exact ⟨write_key k hx hy i j 0,write_key k hx hy i j 1⟩

theorem write_input (hx : Quick S x) : ArrayPrint S (fun a => input (x a)) :=
  write_coords 1 hx (.const 0)

theorem write_gram (hx : Quick S x) (hy : Quick S y) :
    ArrayPrint S (fun a => gram (x a) (y a)) :=
  write_coords 2 hx hy

end BoundaryDomains.Bounded
