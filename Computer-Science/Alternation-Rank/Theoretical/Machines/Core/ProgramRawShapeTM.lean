import Theoretical.Machines.Core.ProgramRawShapeTMModel
import Theoretical.Machines.Core.ProgramShapeFieldsDecoded
import Theoretical.Machines.SAT.SATProgramAllFieldsRound

namespace NPOracle.ProgramRawShapeTM

open Turing StateTransition SATQueryCertificate ThresholdEncoding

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

private theorem header_injective : Function.Injective headerPhase.slot := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private theorem shape_injective : Function.Injective shapePhase.slot := by
  intro a b h
  cases h
  rfl

private theorem initial (raw : List Bool) : StackPhaseLink.image headerPhase blank (initList RankHeaderTM.machine raw) =
    initList machine raw := by
  have eq := StackPhaseLink.place_agrees headerPhase header_injective blank (initList machine raw).stk
    (initList RankHeaderTM.machine raw).stk (fun k => by cases k <;> rfl)
    (fun k h => dite_eq_right (show k ≠ machine.k₀ from fun e => h ⟨.source,e.symm⟩))
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem header_end (h : RankHeaderTM.Header) :
    StackPhaseLink.image headerPhase blank (RankHeaderTM.headerFinal h) =
      ⟨some (.inr (.inr .afterHeader)),.inl {accepted := true},tapes
        {source := h.circuits,remaining := List.replicate h.queries ()} h.signs []⟩ := by
  have eq := StackPhaseLink.place_agrees headerPhase header_injective blank
    (tapes {source := h.circuits,remaining := List.replicate h.queries ()} h.signs []) (RankHeaderTM.headerFinal h).stk
    (fun k => by cases k <;> rfl) (fun k outside => by
      rcases k with (k|k)
      · cases k with
        | source => exact False.elim (outside ⟨.source,rfl⟩)
        | remaining => exact False.elim (outside ⟨.width,rfl⟩)
        | _ => rfl
      · cases k with
        | signs => exact False.elim (outside ⟨.signs,rfl⟩)
        | _ => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

local macro "raw_shape_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,ready,instructions,tapes,ProgramShapeFieldsTM.bank,codeBit,jump,
      Function.update,Sum.elim,Option.isSome,Option.getD,List.head?,List.replicate_succ] <;>
    congr <;> funext k <;> rcases k with (k|k) <;> cases k <;> rfl)

private theorem width_cell (t : ProgramShapeFieldsTM.Tapes) (sgn : List Bool) (used : List Unit) :
    step (ready .width {t with remaining := ()::t.remaining} sgn used) =
      some (ready .width {t with backward := true::t.backward} sgn (()::used)) := by raw_shape_step

private theorem width_end (t : ProgramShapeFieldsTM.Tapes) (sgn : List Bool) (used : List Unit) :
    step (ready .width {t with remaining := []} sgn used) =
      some (ready .restore {t with remaining := [], backward := false::t.backward} sgn used) := by raw_shape_step

private theorem restore_cell (t : ProgramShapeFieldsTM.Tapes) (sgn : List Bool) (used : List Unit) :
    step (ready .restore t sgn (()::used)) = some (ready .restore {t with remaining := ()::t.remaining} sgn used) := by raw_shape_step

private theorem restore_end (t : ProgramShapeFieldsTM.Tapes) (sgn : List Bool) :
    step (ready .restore t sgn []) = some (ready .signs t sgn []) := by raw_shape_step

private theorem signs_cell (t : ProgramShapeFieldsTM.Tapes) (sgn : List Bool) (b : Bool) :
    step (ready .signs t (b::sgn) []) = some (ready .signs {t with backward := b::t.backward} sgn []) := by raw_shape_step

private theorem signs_end (t : ProgramShapeFieldsTM.Tapes) :
    step (ready .signs t [] []) = some ⟨some (.inr (.inl .next)),.inr (.inl {}),tapes t [] []⟩ := by raw_shape_step

private theorem clear_cell (t : ProgramShapeFieldsTM.Tapes) :
    step (ready .clearArity {t with arity := ()::t.arity} [] []) = some (ready .clearArity t [] []) := by raw_shape_step

private theorem clear_end (word : List Bool) :
    step (ready .clearArity {output := word} [] []) = some (haltList machine word) := by
  simp [step,TM2.step,TM2.stepAux,ready,instructions,tapes,ProgramShapeFieldsTM.bank,codeBit,jump,haltList,machine]
  congr
  funext k
  rcases k with (k|k) <;> cases k <;> rfl

private theorem push_repeat {A : Type} (a : A) (n : Nat) (tail : List A) :
    List.replicate n a ++ a::tail = List.replicate (n+1) a ++ tail := by
  rw [List.replicate_succ',List.append_assoc]
  rfl

private theorem write_width (t : ProgramShapeFieldsTM.Tapes) (sgn : List Bool) (n : Nat) (used : List Unit) :
    Runs (ready .width {t with remaining := List.replicate n ()} sgn used)
      (ready .restore {t with remaining := [], backward := false::(List.replicate n true++t.backward)} sgn
        (List.replicate n ()++used)) (n+1) := by
  induction n generalizing t used with
  | zero => exact one (width_end t sgn used)
  | succ n ih =>
    have h := one (width_cell {t with remaining := List.replicate n ()} sgn used)
    simpa only [List.replicate_succ,List.cons_append,push_repeat,Nat.add_comm 1 (n+1)] using
      follow h (ih {t with backward := true::t.backward} (()::used))

private theorem restore_width (t : ProgramShapeFieldsTM.Tapes) (sgn : List Bool) (n : Nat) :
    Runs (ready .restore t sgn (List.replicate n ()))
      (ready .signs {t with remaining := List.replicate n ()++t.remaining} sgn []) (n+1) := by
  induction n generalizing t with
  | zero => exact one (restore_end t sgn)
  | succ n ih =>
    have h := one (restore_cell t sgn (List.replicate n ()))
    simpa only [List.replicate_succ,List.cons_append,push_repeat,Nat.add_comm 1 (n+1)] using
      follow h (ih {t with remaining := ()::t.remaining})

private theorem write_signs (t : ProgramShapeFieldsTM.Tapes) (sgn : List Bool) :
    Runs (ready .signs t sgn [])
      ⟨some (.inr (.inl .next)),.inr (.inl {}),tapes {t with backward := sgn.reverse++t.backward} [] []⟩ (sgn.length+1) := by
  induction sgn generalizing t with
  | nil => exact one (signs_end t)
  | cons b rest ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (rest.length+1)] using follow (one (signs_cell t rest b)) (ih {t with backward := b::t.backward})

private theorem clear_arity (word : List Bool) (n : Nat) :
    Runs (ready .clearArity {arity := List.replicate n (),output := word} [] []) (haltList machine word) (n+1) := by
  induction n with
  | zero => exact one (clear_end word)
  | succ n ih =>
    simpa only [List.replicate_succ,Nat.add_comm 1 (n+1)] using
      follow (one (clear_cell {arity := List.replicate n (),output := word})) ih

private theorem shape_start (n : Nat) (raw hdr : List Bool) :
    StackPhaseLink.image shapePhase blank (ProgramShapeFieldsTM.start n raw hdr) =
      ⟨some (.inr (.inl .next)),.inr (.inl {}),tapes {source := raw, remaining := List.replicate n (), backward := hdr.reverse} [] []⟩ := by
  have eq := StackPhaseLink.place_agrees shapePhase shape_injective blank
    (tapes {source := raw, remaining := List.replicate n (), backward := hdr.reverse} [] [])
    (ProgramShapeFieldsTM.start n raw hdr).stk (fun _ => rfl) (fun k h => by
      cases k with | inl k => exact False.elim (h ⟨k,rfl⟩) | inr k => cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem shape_finish (n : Nat) (word : List Bool) :
    step (StackPhaseLink.image shapePhase blank (ProgramShapeFieldsTM.final n word)) =
      some (ready .clearArity {arity := List.replicate n (),output := word} [] []) := by
  have eq := StackPhaseLink.place_agrees shapePhase shape_injective blank (tapes {arity := List.replicate n (),output := word} [] [])
    (ProgramShapeFieldsTM.final n word).stk (fun _ => rfl) (fun k h => by
      cases k with | inl k => exact False.elim (h ⟨k,rfl⟩) | inr k => cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

theorem prepare (raw : List Bool) {h : RankHeaderTM.Header} (headed : RankHeaderTM.readHeader raw = some h) :
    Runs (initList machine raw) (StackPhaseLink.image shapePhase blank
      (ProgramShapeFieldsTM.start h.queries h.circuits (unary h.queries++h.signs)))
      (RankHeaderTM.headerTime h.queries +1+(h.queries+1)+(h.queries+1)+(h.signs.length+1)) := by
  obtain ⟨total,_⟩ := RankHeaderTM.read_header_success headed
  have scan := StackPhaseLink.embed_run headerPhase header_injective (fun _ => rfl) blank RankHeaderTM.instructions instructions
    (fun _ => rfl) total
  rw [initial,header_end] at scan
  let n := h.queries
  let p : ProgramShapeFieldsTM.Tapes := {source := h.circuits, remaining := List.replicate n (), backward := false::List.replicate n true}
  have hand : step ⟨some (.inr (.inr .afterHeader)),.inl {accepted := true},tapes
      {source := h.circuits,remaining := List.replicate n ()} h.signs []⟩ =
      some (ready .width {source := h.circuits,remaining := List.replicate n ()} h.signs []) := rfl
  have width := write_width {source := h.circuits} h.signs n []
  have restore := restore_width {p with remaining := []} h.signs n
  simp only [p,List.append_nil] at width restore
  have all := follow (follow (follow (follow scan (one hand)) width) restore) (write_signs p h.signs)
  rw [shape_start]
  have bytes : (unary n++h.signs).reverse = h.signs.reverse++false::List.replicate n true := by
    simp [unary,List.reverse_append,List.reverse_replicate]
  simpa only [n,p,bytes] using all

/-- On a decoded input, a plain finite TM2 writes the raw conventional
rank instance used for checking the witness shape. It preserves original
sign, output-circuit, and threshold bits, and physically clears its work
stacks before returning on the standard output tape. -/
theorem compile_raw_shape {raw : List Bool} {I : ProgramRank.Instance} (parsed : ProgramRank.readInstance raw = some I) :
    ∃ output : List Bool, ActualRankEncoding.readInstance output = some (ProgramRank.witnessShape I) ∧
      Nonempty (TM2OutputsInTime machine raw (some output) (timeBound raw.length)) := by
  cases headed : RankHeaderTM.readHeader raw with
  | none => simp [ProgramRank.readInstance,headed] at parsed
  | some h =>
    obtain ⟨suffix,replace,decodes⟩ := ProgramShapeFieldsTM.decoded_shape parsed headed
    let n := h.queries
    let front := unary n++h.signs
    let output := front++ProgramShapeFieldsTM.trueFields 0 n++suffix
    obtain ⟨queries,_,small,source⟩ := SATProgramAllFieldsTM.header_info parsed headed
    have query : n ≤ raw.length := by
      unfold n
      rw [queries]
      exact small
    have input := (RankHeaderTM.read_header_success headed).2
    have size := RankHeaderTM.read_header_sign_length headed
    have headerLength : front.length ≤ raw.length := by
      simp only [front,n,List.length_append,unary_length,size]
      omega
    have read := prepare raw headed
    have shape := StackPhaseLink.embed_run shapePhase shape_injective (fun _ => rfl) blank ProgramShapeFieldsTM.instructions
      instructions (fun _ => rfl) replace
    have clean := follow (one (shape_finish n output)) (clear_arity output n)
    have joined := follow (follow read shape) clean
    have bound : RankHeaderTM.headerTime n+1+(n+1)+(n+1)+(h.signs.length+1)+
      ProgramShapeFieldsTM.timeBound n h.circuits.length front.length+(1+(n+1)) ≤ timeBound raw.length := by
      unfold timeBound RankHeaderTM.headerTime ProgramShapeFieldsTM.timeBound
      have sq : n*n ≤ raw.length*raw.length := Nat.mul_le_mul query query
      have signsLength : h.signs.length ≤ raw.length := by omega
      nlinarith
    exact ⟨output,decodes,widen joined bound⟩

end NPOracle.ProgramRawShapeTM
