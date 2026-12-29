import Theoretical.Foundations.ClauseGraph.LiteralSteps
import Theoretical.Foundations.EtrInput.ReadAddress

/-! # Bounded scans of the three occurrences in each clause -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Effective Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A : Type} {S : Frame A} {p : A → Formula} {i j : A → ℕ}

theorem read_rows : Quick (base formulaCode) Formula.rows := by
  apply (read_unary (Quick.const 0)).ext
  intro r
  exact read_head [] _ _

theorem read_position (hp : Pull (base formulaCode) S p) (hi : Quick S i) :
    Quick S (fun a => position (p a) (i a)) := by
  have hh : Quick S (fun a => (unitCode (p a).rows).length) :=
    (read_rows.comp hp).succ.ext (fun _ => (unit_length _).symm)
  exact EtrInput.locate (h:=fun a => unitCode (p a).rows)
    (s:=fun a => List.ofFn (p a).entry) (fun a => (hp.1 a).symm)
    (fun t => by simp [literalWord]) literal_boundary hh hi
    (EtrInput.quick_field Quick.index.succ)

theorem read_name (hp : Pull (base formulaCode) S p) (hi : Quick S i) :
    Emit S (fun a => (probe (p a) (i a)).1) := by
  apply (EtrInput.emit_word (read_position hp hi).succ).ext
  intro a
  have he : (S a).word = formulaCode (p a) := (hp.1 a).symm
  rw [he]
  rfl

theorem read_sign (hp : Pull (base formulaCode) S p) (hi : Quick S i) :
    Test S (fun a => (probe (p a) (i a)).2) := by
  apply (read_position hp hi).input.ext
  intro a
  rw [Tape.atBit,← hp.1]
  rfl

theorem read_edge (hp : Pull (base formulaCode) S p) (hi : Quick S i) (hj : Quick S j) :
    Test S (fun a => conflictAt (p a) (i a) (j a)) := by
  have hd := (hi.eq hj).not
  have hc := (hi.div (.const 3)).eq (hj.div (.const 3))
  have hn := EtrInput.equal_bits (read_name hp hi) (read_name hp hj)
  have hs := ((read_sign hp hi).iff (read_sign hp hj)).not
  apply (hd.and (hc.or (hn.and hs))).ext
  intro a
  cases e : (probe (p a) (i a)).2 <;> cases f : (probe (p a) (j a)).2 <;>
    simp [conflictAt,e,f]

end BoundaryDomains.ThreeCNF
