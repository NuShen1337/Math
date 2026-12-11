import Theoretical.Machines.Core.ProgramRawShapeTM
import Theoretical.Machines.Core.ProgramShapeFieldsMalformed

namespace NPOracle.ProgramRawShapeTM

open Turing StateTransition ThresholdEncoding SATQueryCertificate

set_option maxRecDepth 4096

private abbrev step := TM2.step instructions
private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : Runs a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

private theorem widen {a b : Cfg} {m n : Nat} (h : Runs a b m) (le : m ≤ n) : Runs a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private abbrev blank : Tapes := fun _ => []

private theorem header_inj : Function.Injective headerPhase.slot := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl
private theorem shape_inj : Function.Injective shapePhase.slot := fun _ _ h => Sum.inl.inj h

private theorem init (raw : List Bool) : StackPhaseLink.image headerPhase blank (initList RankHeaderTM.machine raw) =
    initList machine raw := by
  have eq := StackPhaseLink.place_agrees headerPhase header_inj blank (initList machine raw).stk
    (initList RankHeaderTM.machine raw).stk (fun k => by cases k <;> rfl)
    (fun k h => dite_eq_right (show k ≠ machine.k₀ from fun e => h ⟨.source,e.symm⟩))
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem stop_label (r : RankHeaderTM.Cfg) (halt : RankHeaderTM.machine.step r = none) : r.l = none := by
  obtain ⟨l,v,t⟩ := r
  cases l with | none => rfl | some _ => cases halt

private theorem source_bound {raw : List Bool} {h : RankHeaderTM.Header} (headed : RankHeaderTM.readHeader raw = some h) :
    h.circuits.length ≤ raw.length := by
  unfold RankHeaderTM.readHeader at headed
  cases read : readUnary raw with
  | none => simp [read] at headed
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    have len := readUnary_length read
    by_cases fit : 2*(n*n) ≤ rest.length
    · simp [read,fit] at headed
      subst h
      change (rest.drop (2*(n*n))).length ≤ raw.length
      rw [List.length_drop]
      omega
    · simp [read,fit] at headed

private theorem total_budget {raw : List Bool} {h : RankHeaderTM.Header} (headed : RankHeaderTM.readHeader raw = some h) :
    let n := h.queries
    let front := unary n++h.signs
    RankHeaderTM.headerTime n+1+(n+1)+(n+1)+(h.signs.length+1)+
      ProgramShapeFieldsTM.timeBound n h.circuits.length front.length+1+(n+1) ≤ timeBound raw.length := by
  obtain ⟨_,small⟩ := RankHeaderTM.read_header_success headed
  have signLen := RankHeaderTM.read_header_sign_length headed
  have source := source_bound headed
  dsimp only
  unfold RankHeaderTM.headerTime ProgramShapeFieldsTM.timeBound timeBound
  simp only [List.length_append,unary_length]
  have query : h.queries ≤ raw.length := by omega
  have sq : h.queries*h.queries ≤ raw.length*raw.length := Nat.mul_le_mul query query
  have signs : h.signs.length ≤ raw.length := by omega
  nlinarith

private def rejected (t : Tapes) : Cfg := ⟨none,.inr (.inr (some false)),t⟩

theorem reject_raw_header {raw : List Bool} (bad : RankHeaderTM.readHeader raw = none) :
    ∃ c, Runs (initList machine raw) c (timeBound raw.length) ∧ c.l = none ∧ c.var = .inr (.inr (some false)) := by
  obtain ⟨r,read,stopped,absent⟩ := RankHeaderTM.read_header_reject bad
  have halt := stop_label r stopped
  have notOkay : r.var.accepted = false := by
    cases h : r.var.accepted with
    | false => rfl
    | true => simp [RankHeaderTM.result,h] at absent
  have head := StackPhaseLink.embed_run headerPhase header_inj (fun _ => rfl) blank RankHeaderTM.instructions instructions
    (fun _ => rfl) read
  rw [init] at head
  have close : step (StackPhaseLink.image headerPhase blank r) = some (rejected (StackPhaseLink.place headerPhase blank r.stk)) := by
    unfold StackPhaseLink.image
    rw [halt]
    change some (TM2.stepAux (instructions (.inr (.inr .afterHeader))) (.inl r.var) (StackPhaseLink.place headerPhase blank r.stk)) = _
    simp [instructions,TM2.stepAux,headerPhase,Sum.elim,notOkay,reject,rejected]
  exact ⟨_,widen (follow head (one close)) (by unfold timeBound; nlinarith),rfl,rfl⟩

theorem reject_raw_fields {raw : List Bool} {h : RankHeaderTM.Header} (headed : RankHeaderTM.readHeader raw = some h)
    (bad : ActualRankEncoding.readFields (fun _ : Fin h.queries => ProgramRank.readProgram) h.circuits = none) :
    ∃ c, Runs (initList machine raw) c (timeBound raw.length) ∧ c.l = none ∧ c.var = .inr (.inr (some false)) := by
  let front := unary h.queries++h.signs
  have head := prepare raw headed
  obtain ⟨c,read,halt,no⟩ := ProgramShapeFieldsTM.run_bad_fields h.queries h.circuits front bad
  have phase := StackPhaseLink.embed_run shapePhase shape_inj (fun _ => rfl) blank ProgramShapeFieldsTM.instructions instructions
    (fun _ => rfl) read
  have close : step (StackPhaseLink.image shapePhase blank c) = some (rejected (StackPhaseLink.place shapePhase blank c.stk)) := by
    unfold StackPhaseLink.image
    rw [halt]
    change some (TM2.stepAux (instructions (.inr (.inr .afterFields))) (shapePhase.save c.var)
      (StackPhaseLink.place shapePhase blank c.stk)) = _
    simp [instructions,TM2.stepAux,shapePhase,Sum.elim,no,reject,rejected]
  have bound := total_budget headed
  exact ⟨_,widen (follow (follow head phase) (one close)) (by dsimp [front] at *; omega),rfl,rfl⟩

private theorem shape_ready_exit (n : Nat) (word : List Bool) :
    step (StackPhaseLink.image shapePhase blank (ProgramShapeFieldsTM.final n word)) =
      some (ready .clearArity {arity := List.replicate n (),output := word} [] []) := by
  have eq := StackPhaseLink.place_agrees shapePhase shape_inj blank (tapes {arity := List.replicate n (),output := word} [] [])
    (ProgramShapeFieldsTM.final n word).stk (fun _ => rfl) (fun k h => by
      cases k with | inl k => exact False.elim (h ⟨k,rfl⟩) | inr k => cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem clear_output (word : List Bool) (n : Nat) :
    Runs (ready .clearArity {arity := List.replicate n (),output := word} [] []) (haltList machine word) (n+1) := by
  induction n with
  | zero =>
    apply one
    simp [step,TM2.step,TM2.stepAux,ready,instructions,tapes,ProgramShapeFieldsTM.bank,codeBit,jump,haltList,machine]
    funext k
    rcases k with (k|k) <;> cases k <;> rfl
  | succ n ih =>
    have first : step (ready .clearArity {arity := List.replicate (n+1) (),output := word} [] []) =
        some (ready .clearArity {arity := List.replicate n (),output := word} [] []) := by
      simp [step,TM2.step,TM2.stepAux,ready,instructions,tapes,ProgramShapeFieldsTM.bank,codeBit,jump,
        List.replicate_succ,List.head?,Option.isSome,Sum.elim]
      funext k
      rcases k with (k|k) <;> cases k <;> rfl
    simpa only [Nat.add_comm 1 (n+1)] using follow (one first) ih

/-- Emit the original output suffix verbatim even when it is malformed.
The ordinary shape verifier can therefore apply its own circuit parser
to the same suffix and reject it there. -/
theorem compile_fields {raw suffix : List Bool} {h : RankHeaderTM.Header} {programs : Fin h.queries → List Bool}
    (headed : RankHeaderTM.readHeader raw = some h)
    (parsed : ActualRankEncoding.readFields (fun _ : Fin h.queries => ProgramRank.readProgram) h.circuits = some (programs,suffix)) :
    let front := unary h.queries++h.signs
    let bits := front++ProgramShapeFieldsTM.trueFields 0 h.queries++suffix
    Nonempty (TM2OutputsInTime machine raw (some bits) (timeBound raw.length)) := by
  let front := unary h.queries++h.signs
  let bits := front++ProgramShapeFieldsTM.trueFields 0 h.queries++suffix
  have head := prepare raw headed
  have fields := ProgramShapeFieldsTM.run_decoded_fields parsed front
  have placed := StackPhaseLink.embed_run shapePhase shape_inj (fun _ => rfl) blank ProgramShapeFieldsTM.instructions
    instructions (fun _ => rfl) fields
  have clean := follow (one (shape_ready_exit h.queries bits)) (clear_output bits h.queries)
  have whole := follow (follow head placed) clean
  have time (a b c : Nat) : a+b+(1+(c+1)) = a+b+1+(c+1) := by omega
  rw [time] at whole
  exact widen whole (total_budget headed)

theorem shape_bad_output {h : RankHeaderTM.Header} {suffix : List Bool}
    (len : h.signs.length = 2*(h.queries*h.queries)) (bad : ActualRankEncoding.readCircuit h.queries suffix = none) :
    ActualRankEncoding.readInstance ((unary h.queries++h.signs)++ProgramShapeFieldsTM.trueFields 0 h.queries++suffix) = none := by
  let n := h.queries
  let fields := ProgramShapeFieldsTM.trueFields 0 n
  have reader : RankHeaderTM.readHeader ((unary n++h.signs)++fields++suffix) = some ⟨n,h.signs,fields++suffix⟩ := by
    have fit : h.signs.length ≤ (h.signs++(fields++suffix)).length := by simp
    simp only [RankHeaderTM.readHeader,List.append_assoc,readUnary_encode,bind,Option.bind_some,
      ← len,ite_eq_left fit,List.take_left,List.drop_append_length,n]
  rw [← RankHeaderTM.read_with_header_eq]
  unfold RankHeaderTM.readWithHeader
  change (RankHeaderTM.readHeader ((unary n++h.signs)++fields++suffix)).bind _ = _
  rw [reader,Option.bind_some]
  have pureFields : ActualRankEncoding.readFields (fun i : Fin n => ActualRankEncoding.readCircuit i.val) (fields++suffix) =
      some ((fun i : Fin n => BooleanCircuit.constant i.val true),suffix) := by
    rw [show fields = _ from ProgramShapeFieldsTM.trueFields_eq n]
    exact ActualRankEncoding.readFields_encode (fun _ => ActualRankEncoding.encodeCircuit)
      (fun i : Fin n => ActualRankEncoding.readCircuit i.val) (fun i => BooleanCircuit.constant i.val true)
      (fun _ _ => ActualRankEncoding.readCircuit_encode _ _) suffix
  change (ActualRankEncoding.readFields (fun i : Fin n => ActualRankEncoding.readCircuit i.val) (fields++suffix)).bind _ = _
  rw [pureFields,Option.bind_some]
  change (ActualRankEncoding.readCircuit h.queries suffix).bind _ = _
  rw [bad]
  rfl

end NPOracle.ProgramRawShapeTM
