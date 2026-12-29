import Theoretical.Inverse.Specialize.RegisterLiteral
import Theoretical.Foundations.Oracle.NatRules

/-! # Two fixed programs for pairing and unpairing row numbers -/

namespace BoundaryDomains.Counter

open Effective

theorem preamble :
    ∃ p : Cmd, ∀ e s, ∃ t, Does (.seq (literal e) (overwrite p)) s t ∧
      t 0=Nat.pair e (s 0) ∧ t 1=s 1 := by
  have h : Computable (fun z : ℕ × ℕ => Nat.pair z.1 z.2) :=
    Primrec₂.natPair.to_comp.comp .fst .snd
  obtain ⟨p,hp⟩ := binary h (by decide : 2<3) (by decide : 0<3)
  refine ⟨p,fun e s => ?_⟩
  obtain ⟨u,hu,hk,he⟩ := hp (write s 2 e)
  obtain ⟨t,ht,ha,hb⟩ := replace_first hu hk
  refine ⟨t,(load_literal e s).seq ht,?_,hb.trans (away (by decide : 1≠2) _ _)⟩
  exact ha.trans (by simpa [write] using he)

theorem postamble :
    ∃ p : Cmd, ∀ s, ∃ t, Does (overwrite p) s t ∧ t 0=nextIndex (s 0) ∧ t 1=s 1 := by
  have h : Run Zero nextIndex := (Run.id.nsub (Run.const 1)).unpair.right.succ
  obtain ⟨p,hp⟩ := unary h.computable (by decide : 0<3)
  refine ⟨p,fun s => ?_⟩
  obtain ⟨u,hu,hk,he⟩ := hp s
  obtain ⟨t,ht,ha,hb⟩ := replace_first hu hk
  exact ⟨t,ht,ha.trans he,hb⟩

end BoundaryDomains.Counter
