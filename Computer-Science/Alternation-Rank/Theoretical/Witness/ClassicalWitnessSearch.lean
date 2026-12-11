import Theoretical.Witness.WitnessBatchesModel
import Theoretical.Witness.WitnessThreshold
import Paper.MonotoneBatches

namespace NPOracle.WitnessBatchPlan

open OrderedWitness

variable {a marks r m : Nat}

private noncomputable def monotoneQuery (q : MonotoneTest (Fin (a + 1)) (· ≤ ·)) :
    WitnessQuestion a marks :=
  (monotone_query_realization q).choose

private theorem monotone_query_spec (q : MonotoneTest (Fin (a + 1)) (· ≤ ·)) :
    (monotoneQuery (marks := marks) q).cost ≤ 1 ∧
      ∀ i (z : Witnesses a marks), (monotoneQuery q).answer (active i) z = q.answer i :=
  (monotone_query_realization q).choose_spec

private noncomputable def compileMonotone :
    {r m : Nat} → MonotoneBatchPlan (Fin (a + 1)) (· ≤ ·) r m → WitnessBatchPlan a marks r m
  | _, _, .stop b => .stop b
  | _, _, .batch (m := m) qs next =>
    (congrArg (· + m) (qs.length_map (monotoneQuery (marks := marks))).symm) ▸
      .batch (qs.map monotoneQuery) (fun bits => compileMonotone (next bits))

private theorem tree_cast_budget {m' : Nat} (e : m = m') (P : WitnessBatchPlan a marks r m) :
    tree (e ▸ P) = P.tree := by
  subst m'
  rfl

private theorem ask_batch_eval {labels : Nat} (qs : List (WitnessQuestion labels marks))
    (next : List Bool → OracleDecision (WitnessQuestion labels marks) Bool)
    (answer : WitnessQuestion labels marks → Bool) :
    (askBatch qs next).eval answer = (next (qs.map answer)).eval answer := by
  induction qs generalizing next with
  | nil => rfl
  | cons q qs ih => exact ih _

private theorem ask_batch_trace {labels : Nat} (qs : List (WitnessQuestion labels marks))
    (next : List Bool → OracleDecision (WitnessQuestion labels marks) Bool)
    (answer : WitnessQuestion labels marks → Bool) :
    (askBatch qs next).trace answer = qs ++ (next (qs.map answer)).trace answer := by
  induction qs generalizing next with
  | nil => rfl
  | cons q qs ih =>
    change q :: (askBatch qs (fun bits => next (answer q :: bits))).trace answer = _
    rw [ih]
    rfl

private theorem compiled_eval (P : MonotoneBatchPlan (Fin (a + 1)) (· ≤ ·) r m)
    (i : Fin (a + 1)) (z : Witnesses a marks) :
    (compileMonotone P).tree.eval (fun q => q.answer (active i) z) = P.eval i := by
  induction P with
  | stop b => rfl
  | batch qs next ih =>
    have hanswers :
        (qs.map (monotoneQuery (marks := marks))).map (fun q => q.answer (active i) z) =
          qs.map (fun q => q.answer i) := by
      simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left (fun q _ => (monotone_query_spec q).2 i z)
    simp only [compileMonotone, tree_cast_budget, tree, ask_batch_eval, MonotoneBatchPlan.eval, hanswers]
    exact ih _

private theorem query_list_cost (qs : List (MonotoneTest (Fin (a + 1)) (· ≤ ·))) :
    (((qs.map (monotoneQuery (marks := marks))).map WitnessQuestion.cost)).sum ≤ qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    exact (Nat.add_le_add (monotone_query_spec (marks := marks) q).1 ih).trans_eq (Nat.add_comm 1 _)

private theorem compiled_cost (P : MonotoneBatchPlan (Fin (a + 1)) (· ≤ ·) r m)
    (answer : WitnessQuestion a marks → Bool) :
    (((compileMonotone P).tree.trace answer).map WitnessQuestion.cost).sum ≤ m := by
  induction P with
  | stop b => simp [compileMonotone, tree, OracleDecision.trace]
  | batch qs next ih =>
    simp only [compileMonotone, tree_cast_budget, tree, ask_batch_trace, List.map_append, List.sum_append]
    exact Nat.add_le_add (query_list_cost qs) (ih _)

/-- An abstract classical batch search can use real nondeterministic questions
with at most one membership test per accepting branch, preserving both
path budgets and every answer. -/
theorem classical_search_realization (P : MonotoneBatchPlan (Fin (a + 1)) (· ≤ ·) r m) :
    ∃ Q : WitnessBatchPlan a marks r m,
      (∀ (i : Fin (a + 1)) (z : Witnesses a marks),
        Q.tree.eval (fun q => q.answer (active i) z) = P.eval i) ∧
      ∀ answer : WitnessQuestion a marks → Bool,
        ((Q.tree.trace answer).map WitnessQuestion.cost).sum ≤ m :=
  ⟨compileMonotone P, compiled_eval P, compiled_cost P⟩

/-- The classical balanced capacity is sufficient for exact computation
on the genuine threshold witness family. -/
theorem ordered_classical_witness_upper (h : a + 1 ≤ balancedCapacity r m) :
    ∃ Q : WitnessBatchPlan a marks r m,
      (∀ (i : Fin (a + 1)) (z : Witnesses a marks),
        Q.tree.eval (fun q => q.answer (active i) z) = parityLabel i) ∧
      ∀ answer : WitnessQuestion a marks → Bool,
        ((Q.tree.trace answer).map WitnessQuestion.cost).sum ≤ m := by
  obtain ⟨P, hP⟩ := bounded_rank_search (le := (· ≤ ·))
    (fun i : Fin (a + 1) => i.val) (fun _ _ hij => hij) (fun k => k % 2 == 1)
    a r m (fun i => Nat.le_of_lt_succ i.isLt) h
  obtain ⟨Q, hQ, hcost⟩ := classical_search_realization P
  exact ⟨Q, fun i z => (hQ i z).trans (hP i), hcost⟩

/-- Splitting q bits into r blocks gives the original classical budget
r times two to the ceiling of q/r, minus one query per block. -/
theorem binary_classical_witness_upper (q r marks : Nat) (hr : 0 < r) :
    let b := (2 : Nat) ^ ((q + r - 1) / r) - 1
    ∃ Q : WitnessBatchPlan (2 ^ q - 1) marks r (r * b),
      (∀ (i : Fin ((2 : Nat) ^ q - 1 + 1)) (z : Witnesses (2 ^ q - 1) marks),
        Q.tree.eval (fun w => w.answer (active i) z) = parityLabel i) ∧
      ∀ answer : WitnessQuestion (2 ^ q - 1) marks → Bool,
        ((Q.tree.trace answer).map WitnessQuestion.cost).sum ≤ r * b := by
  let b := (2 : Nat) ^ ((q + r - 1) / r) - 1
  have hpow : q ≤ ((q + r - 1) / r) * r := by
    rw [Nat.mul_comm]
    have he := Nat.mod_add_div (q + r - 1) r
    have hm := Nat.mod_lt (q + r - 1) hr
    omega
  have hb : b + 1 = (2 : Nat) ^ ((q + r - 1) / r) := by
    dsimp [b]
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : Nat)) _))
  have h : (2 : Nat) ^ q - 1 + 1 ≤ balancedCapacity r (r * b) := by
    apply (balanced_capacity_exact _ _ _).mp
    refine ⟨List.replicate r b, by simp, by simp, ?_⟩
    rw [List.map_replicate, List.prod_replicate, hb, ← pow_mul,
      Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : Nat)) q))]
    exact Nat.pow_le_pow_right (by decide) hpow
  exact ordered_classical_witness_upper h

end NPOracle.WitnessBatchPlan
