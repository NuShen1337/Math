import Statement.Foundations.SourcePrograms.InterpreterInputs

/-! # Specializing the universal program to a fixed parameter -/

noncomputable section
namespace BoundaryDomains.Effective

open Nat.Partrec Denumerable Encodable

theorem specialize_blank {f : ℕ →. ℕ} (hf : Partrec f) :
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ e, programHalts (b e) 0 ↔ (f e).Dom := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨fun e => encode (c.comp (Code.const e)),
    Primrec.to_comp (Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.const c) Code.primrec_const)),?_⟩
  intro e
  simp [programHalts,Code.eval,hc]
  exact iff_of_eq (congrArg Part.Dom (Part.bind_some e f))

theorem specialize_level {f : ℕ × ℕ →. ℕ} (hf : Partrec f) :
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ e n, programHalts (b e) n ↔ (f (e,n)).Dom := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (hf.comp Computable.unpair))
  refine ⟨fun e => encode (c.curry e),
    Primrec.to_comp (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)),?_⟩
  intro e n
  simp [programHalts,hc]

theorem programHalts_enumerable :
    Partrec (fun c : ℕ => Code.eval (ofNat Code c) 0) :=
  Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)

theorem haltingSentence_iff (c n : ℕ) : haltingSentence c n ↔ programHalts c n := by
  unfold haltingSentence programHalts
  rw [Part.dom_iff_mem]
  simp only [Code.evaln_complete,Option.isSome_iff_exists]
  exact exists_comm

end BoundaryDomains.Effective
