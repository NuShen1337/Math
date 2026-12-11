import Theoretical.Witness.RelativeRunModel
import Theoretical.Witness.LayerQuery

namespace NPOracle.OracleDiagonal.Relative

open WitnessBatchPlan

variable {C : Type} (step : C → Action C) (s : Nat)

theorem run_local (t r : Nat) (c : C) : LengthLocal s (fun O => run step s O t r c) := by
  intro O P h
  induction t generalizing c r with
  | zero => rfl
  | succ t ih =>
    simp only [run]
    cases e : step c with
    | halt b => rfl
    | next d => exact ih _ _
    | direct w k =>
      by_cases hw : w.length ≤ s
      · simp only [ite_eq_left hw,h w hw]; exact ih _ _
      · simp only [ite_eq_right hw]
    | send qs k =>
      cases r with
      | zero => rfl
      | succ r =>
        by_cases allowed : Allowed s qs
        · have he : qs.map (LayerQuery.answer O) = qs.map (LayerQuery.answer P) := by
            refine List.map_congr_left fun u hu => ?_
            exact u.answer_length_local O P (fun w hw => h w (hw.trans (allowed.2 u hu).1))
          simp only [ite_eq_left allowed,he]
          exact ih _ _
        · simp only [ite_eq_right allowed]

variable (q : Nat) (bg : Oracle)

/-- Classify direct accesses, including malformed addresses and
same-layer words that are outside the set of legal labels. -/
theorem resolve (w : Word) :
    (∃ b, ∀ (a : Active q) (z : Marks q), patched q bg a z w = b) ∨
    ∃ u : LayerAddress q, ∀ (a : Active q) (z : Marks q),
      patched q bg a z w = (WitnessQuestion.member u).answer a z := by
  by_cases h : ∃ u : LayerAddress q, encodeLayerAddress q u = w
  · obtain ⟨u,rfl⟩ := h
    refine Or.inr ⟨u,fun a z => Bool.eq_iff_iff.mpr ?_⟩
    unfold WitnessQuestion.answer
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    exact witnessPayload_answer q (Nat.sub_le _ _) le_rfl a z bg u.1 u.2
  · by_cases e : layer w = q
    · refine Or.inl ⟨false,fun a z => ?_⟩
      rw [patched,install,ite_eq_left e,witnessPayload]
      apply @decide_eq_false _ (Classical.propDecidable _)
      rintro ⟨i,_,hi⟩
      exact h ⟨(i,z i),hi.symm⟩
    · exact Or.inl ⟨bg w,fun a z => ite_eq_right e⟩

theorem batch_trace (qs : List (Question q)) (next : Word → OracleDecision (Question q) Bool)
    (ans : Question q → Bool) :
    (askBatch qs next).eval ans = (next (qs.map ans)).eval ans ∧
    (askBatch qs next).trace ans = qs ++ (next (qs.map ans)).trace ans := by
  induction qs generalizing next with
  | nil => exact ⟨rfl,rfl⟩
  | cons u qs ih =>
    obtain ⟨out,tr⟩ := ih (fun bits => next (ans u :: bits))
    exact ⟨out,congrArg (u :: ·) tr⟩

theorem compiled_cost (qs : List LayerQuery) (h : Allowed s qs) :
    ((qs.map (LayerQuery.compile q bg)).map WitnessQuestion.cost).sum ≤ s*s := by
  have le (xs : List LayerQuery) (hx : ∀ u ∈ xs, u.budget ≤ s) :
      ((xs.map (LayerQuery.compile q bg)).map WitnessQuestion.cost).sum ≤ xs.length*s := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul, Nat.add_comm (xs.length*s)]
      exact Nat.add_le_add ((LayerQuery.compile_cost q bg u).trans (hx _ List.mem_cons_self))
        (ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)))
  exact (le qs fun u hu => (h.2 u hu).2).trans (Nat.mul_le_mul_right s h.1)

end NPOracle.OracleDiagonal.Relative
