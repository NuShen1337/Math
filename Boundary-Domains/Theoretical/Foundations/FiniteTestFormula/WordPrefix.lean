import Statement.Foundations.FiniteTestFormula.NumberReader
import Theoretical.Foundations.FiniteTestLoops.WordFlatten

/-! # Writing unary and length-delimited binary fields -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem emit_unit (hn : Quick S n) : Emit S (fun a => unitCode (n a)) :=
  (Emit.replicate hn true).append (Emit.literal [false])

theorem emit_field {u : A → List Bool} (hu : Emit S u) : Emit S (fun a => fieldCode (u a)) :=
  (emit_unit hu.1).append hu

theorem emit_binary (hn : Quick S n) : Emit S (fun a => binary (n a)) :=
  emit_field (Emit.bits hn.width (h := fun a => (n a.1).testBit a.2)
    (hn.up.bit Quick.index))

theorem word_true (hx : Quick S x) :
    Test S (fun a => (S a).word[x a]? = some true) := by
  apply hx.input.ext
  intro a
  rw [Tape.atBit]
  cases (S a).word[x a]? <;> simp

theorem read_unary (hx : Quick S x) : Quick S (fun a => unaryAt (S a).word (x a)) := by
  have ht := Quick.index.all_le (word_true (hx.up.up.add Quick.index))
  apply (Quick.length.sum (ht.ite (.const 1) (.const 0))).ext
  intro a
  unfold unaryAt
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [extend,Tape.push]
  congr 1

end BoundaryDomains.Bounded
