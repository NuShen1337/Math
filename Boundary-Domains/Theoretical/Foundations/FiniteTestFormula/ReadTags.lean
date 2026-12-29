import Statement.Foundations.FiniteTestFormula.PacketCode
import Theoretical.Foundations.FiniteTestFormula.WordPrefix

/-! # Register programs for the fixed fields -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem tag_at (hx : Quick S x) : Quick S (fun a => readTag (S a).word (x a)) :=
  (word_true hx).ite (.const 2) ((word_true hx.succ).ite (.const 1) (.const 0))

theorem packets_at (hx : Quick S x) : Access S (fun a => readPacket (S a).word (x a)) := by
  have ht := tag_at hx
  have hk := hx.add (.const 2)
  have hi := read_unary hk
  have ha := hk.add hi.succ
  have hj := read_unary ha
  have hb := ha.add hj.succ
  exact ⟨ht,hi,(ht.eq (.const 0)).ite (.const 0) hj,
    (ht.eq (.const 1)).ite (read_unary hb) (.const 0)⟩

theorem Access.length {u : A → Packet} (hu : Access S u) :
    Quick S (fun a => (u a).span) := by
  have h := (Quick.const 2).add hu.2.1.succ
  have hj := (hu.1.eq (.const 0)).ite (.const 0) hu.2.2.1.succ
  have hk := (hu.1.eq (.const 1)).ite hu.2.2.2.succ (.const 0)
  exact (h.add hj).add hk

theorem Access.comp {u : A → Packet} (hu : Access S u) (hf : Pull S T f) :
    Access T (fun b => u (f b)) :=
  ⟨hu.1.comp hf,hu.2.1.comp hf,hu.2.2.1.comp hf,hu.2.2.2.comp hf⟩

theorem Access.ext {u v : A → Packet} (hu : Access S u) (he : ∀ a, u a = v a) :
    Access S v := by
  rw [← funext he]
  exact hu

theorem Access.default {u : A → Packet} [DecidablePred p]
    (hp : Test S p) (hu : Access S u) :
    Access S (fun a => if p a then u a else ⟨0,0,0,0⟩) := by
  refine ⟨(hp.ite hu.1 (.const 0)).ext ?_,(hp.ite hu.2.1 (.const 0)).ext ?_,
    (hp.ite hu.2.2.1 (.const 0)).ext ?_,(hp.ite hu.2.2.2 (.const 0)).ext ?_⟩
  all_goals intro a; by_cases h : p a <;> simp [h]

end BoundaryDomains.Bounded
