import Theoretical.Machines.SAT.SATProgramRawSignsArchiveModel
import Theoretical.Machines.SAT.SATProgramRawSignsSetup

namespace NPOracle.SATProgramRawSignsTM

open Turing StateTransition SATQueryCertificate

noncomputable section

private theorem handoff_success (G : Generator) (raw : List Bool) (n : Nat) :
    TM2.step (instructions G) (StackPhaseLink.image (fieldsPhase G) (blank G) (SATProgramAllFieldsTM.success G raw n)) =
      some (success G raw n) := by
  have eq := StackPhaseLink.place_agrees (fieldsPhase G) (fields_injective G) (blank G) (successTapes G raw n)
    (SATProgramAllFieldsTM.success G raw n).stk (fun _ => rfl) (fun k h => by
      cases k with | inl k => exact False.elim (h ⟨k,rfl⟩) | inr k => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

/-- Recover the exact physical continuation after a successful raw sign
check. Only the field stream and the unary width needed by the certificate
checker remain. -/
theorem run_with_archives (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (respects : Respects I.signs.graph (ProgramRank.system G I)) :
    Runs G (initList (machine G) raw) (success G header.circuits I.queries)
      (timeBound G raw.length (SATProgramAllFieldsTM.selectedClock G raw.length)) := by
  obtain ⟨queries,_,_,_⟩ := SATProgramAllFieldsTM.header_info parsed headed
  have len := RankHeaderTM.read_header_sign_length headed
  let n := I.queries
  let p := header.signs.take (n*n)
  let q := header.signs.drop (n*n)
  have lenP : p.length = n*n := by
    apply List.length_take_of_le
    rw [len,queries]
    dsimp only [n]
    omega
  have lenQ : q.length = n*n := by
    simp only [q,List.length_drop,len,queries,n,Nat.two_mul,Nat.add_sub_cancel_left]
  have joined : p++q = header.signs := List.take_append_drop _ _
  have setup := run_setup G headed p q (by rw [queries]; exact lenP) joined
  rw [queries] at setup
  obtain ⟨c,ran,_,correct,saved⟩ := SATProgramAllFieldsTM.run_all_fields G parsed headed p q lenP lenQ joined
  have eq := saved (correct.mpr respects)
  subst c
  have core := StackPhaseLink.embed_run (fieldsPhase G) (fields_injective G) (fun _ => rfl) (blank G)
    (SATProgramAllFieldsTM.instructions G) (instructions G) (fun _ => rfl) ran
  exact follow G (follow G setup core) (one G (handoff_success G header.circuits I.queries))

end

end NPOracle.SATProgramRawSignsTM
