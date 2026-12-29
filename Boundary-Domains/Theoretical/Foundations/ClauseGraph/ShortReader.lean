import Theoretical.Foundations.ClauseGraph.ShortParsing
import Theoretical.Foundations.ClauseGraph.OccurrenceReader
import Theoretical.Foundations.EtrInput.FlatRecords

/-! # Bounded scans on the original clauses before padding -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset Filter Topology
open scoped Classical ComplexOrder

open Bounded
open FiniteTest hiding Test
open EtrInput

variable {A : Type} {S : Frame A} {i : A → ℕ}

theorem quick_end (hi : Quick S i) :
    Quick S (fun a => shortEnd (S a).word (i a)) := by
  have hn := read_unary hi
  have hx := quick_unary hi
  have hy := quick_field hx.succ
  have hz := quick_field hy.succ
  exact (hn.eq (.const 0)).ite hx ((hn.eq (.const 1)).ite hy
    ((hn.eq (.const 2)).ite hz (quick_field hz.succ)))

theorem emit_literal (hi : Quick S i) :
    Emit S (fun a => copyLiteral (S a).word (i a)) :=
  emit_slice hi ((quick_field hi.succ).sub hi)

theorem emit_expanded (hi : Quick S i) :
    Emit S (fun a => expandAt (S a).word (i a)) := by
  have hn := read_unary hi
  have hj := quick_unary hi
  have hk := quick_field hj.succ
  have hx := emit_literal hj
  have hy := emit_literal hk
  have hz := emit_literal (quick_field hk.succ)
  exact Emit.ite (hn.eq (.const 0)) (.literal (paddedBlock .empty))
    (Emit.ite (hn.eq (.const 1)) ((hx.append hx).append hx)
      (Emit.ite (hn.eq (.const 2)) ((hx.append hy).append hy) ((hx.append hy).append hz)))

theorem short_count : Quick (base shortCode) List.length := by
  apply (read_unary (Quick.const 0)).ext
  intro p
  exact read_head [] _ _

theorem short_position :
    Quick (extend (base shortCode)) (fun a => locateShort a.1 a.2) := by
  have hh : Quick (extend (base shortCode)) (fun a => (unitCode a.1.length).length) :=
    short_count.up.succ.ext (fun _ => (unit_length _).symm)
  exact locate (h := fun a => unitCode a.1.length) (s := Prod.fst) (f := shortWord)
    (fun _ => rfl) (fun c => by simp [shortWord,unit_length]) short_end
    hh Quick.index (quick_end Quick.index)

theorem emit_short_list {f : ShortClause → Bits} {g : Bits → ℕ → Bits}
    (h : ∀ u c v, g (u ++ (shortWord c ++ v)) u.length = f c)
    (hs : Emit (extend (base shortCode))
      (fun z => g (shortCode z.1) (locateShort z.1 z.2))) :
    Emit (base shortCode) (fun p => p.flatMap f) := by
  refine emit_records short_count (fun _ => le_rfl) ?_
  apply (Emit.ite (Quick.index.lt short_count.up) hs (.literal [])).ext
  rintro ⟨p,j⟩
  dsimp only
  by_cases hj : j < p.length
  · rw [ite_eq_left hj,dite_eq_left hj,shortCode,present_record _ _ hj]
    exact h _ _ _
  · rw [ite_eq_right hj,dite_eq_right hj]

end BoundaryDomains.ThreeCNF
