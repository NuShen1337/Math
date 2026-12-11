import Theoretical.Hierarchy.Field.CoordinateCheckerResourcesModel
import Theoretical.Hierarchy.Field.CoordinateCheckerQueryBound
import Theoretical.Rank.ActualRankEncoding

namespace NPOracle.OracleDecision

theorem trace_collect {Q A : Type} (answer : Q → Bool) (n : Nat) (queries : Fin n → OracleDecision Q A) :
    (collect n queries).trace answer = (List.finRange n).flatMap fun i => (queries i).trace answer := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [collect, trace_and_then, ih, trace, List.finRange_succ, List.flatMap_map]

end NPOracle.OracleDecision

namespace NPOracle.LocalArithmetization.CoordinateCircuit

open OracleDecision

variable {F : Type} [Field F] [DecidableEq F] {h : Nat}

theorem compiled_query_word_length (field : List F) (hfield : 0 < field.length)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List F) (w : Nat) :
    (ActualRankEncoding.encodeCircuit (compiledCircuit w field code coord cs history)).length ≤
      queryWordBound w cs.length h field.length := by
  rw [compiledCircuit, ActualRankEncoding.encodeOfFormula_length]
  have hp := (ThresholdEncoding.formula_lengths (compile w field code coord cs history)).2
  have hsize := compiled_coordinate_formula_size field hfield code coord cs hlocal history w
  unfold queryWordBound
  apply Nat.add_le_add_left
  exact (Nat.le_add_right _ 1).trans (hp.trans (Nat.mul_le_mul_left _ hsize))

private theorem queryWordBound_mono {n m gates h size : Nat} (he : n ≤ m) :
    queryWordBound n gates h size ≤ queryWordBound m gates h size := by
  simp only [queryWordBound]
  gcongr

variable [Module (ZMod 2) F]

private theorem message_trace (field : List F) (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → F)
    (history : List F) (w : Nat) (answer : CircuitQuery → Bool) :
    (messageDecision field code basis coords cs nodes history w).trace answer =
      (List.finRange (degreeBound cs + 1)).flatMap fun j =>
        (List.finRange h).map fun i =>
          ⟨_, compiledCircuit w field code (coords i) cs (history ++ [nodes j])⟩ := by
  simp only [messageDecision, trace_and_then, trace, List.append_nil, trace_collect]
  apply List.flatMap_congr
  intro j _
  induction List.finRange h with
  | nil => rfl
  | cons i rest ih => simp [ih]

/-- The bit bound applies to every query, even after incorrect earlier
replies. The current round uses no more free slots than the initial round. -/
theorem checker_trace_query_word_bound (field : List F) (hfield : 0 < field.length)
    (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → F) (answer : CircuitQuery → Bool) (r : Nat)
    (history : List F) (tape : Fin r → F) (claim : F) :
    ∀ q ∈ (checkerDecision field code basis coords cs nodes history tape claim).trace answer,
      (ActualRankEncoding.encodeCircuit q.2).length ≤ queryWordBound r cs.length h field.length := by
  induction r generalizing history claim with
  | zero => simp [checkerDecision, trace]
  | succ r ih =>
    intro q hq
    rw [checkerDecision, trace_and_then] at hq
    have mono := queryWordBound_mono (gates := cs.length) (h := h) (size := field.length) (Nat.le_succ r)
    rcases List.mem_append.mp hq with hm | hr
    · rw [message_trace] at hm
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
      exact (compiled_query_word_length field hfield code (coords i) cs hlocal (history ++ [nodes j]) r).trans mono
    · split at hr
      · exact (ih _ _ _ _ hr).trans mono
      · simp [trace] at hr

end NPOracle.LocalArithmetization.CoordinateCircuit
