import Theoretical.Machines.Core.QueryEquivalenceModel
import Theoretical.Rank.RankQueries

namespace NPOracle

namespace QuantumQuery

variable {S T Q Q' : Type}

/-- Address zero, which always answers YES, needs only the false dummy and
an input-independent target flip. Other addresses are unchanged. -/
theorem threshold_zero_from_dummy {a : Nat} (i : Fin (a + 1)) (cut : Fin (a + 2)) :
    thresholdAnswer i cut =
      Bool.xor (decide (cut = 0))
        (thresholdAnswer i (if cut = 0 then Fin.last (a + 1) else cut)) := by
  by_cases h : cut = 0
  · subst cut
    simp [thresholdAnswer, Nat.not_le_of_lt i.isLt]
  · simp [h]

private def Plan.rekey {B : Type} [Fintype B] {width : Nat → Nat}
    (P : Plan Q B width) (key : Q → Q') (flip : Bool) : Plan Q' B width where
  initial := P.initial
  initial_unit := P.initial_unit
  batch i := ⟨(P.batch i).Label, (P.batch i).Work, (P.batch i).layout, key ∘ (P.batch i).key⟩
  post := P.post
  post_isometry := P.post_isometry
  post_zero := P.post_zero
  output b := Bool.xor flip (P.output b)

private theorem Plan.rekey_state {B : Type} [Fintype B] {width : Nat → Nat}
    (P : Plan Q B width) (key : Q → Q') (flip : Bool) (stages : Nat) (answer : Q' → Bool) :
    (P.rekey key flip).state stages answer = P.state stages (answer ∘ key) := by
  induction stages with
  | zero => rfl
  | succ i ih =>
    change (P.rekey key flip).step i answer ((P.rekey key flip).state i answer) =
      P.step i (answer ∘ key) (P.state i (answer ∘ key))
    rw [ih]
    rfl

theorem achieves_of_rekey {answer : S → Q → Bool} {goal : S → Bool}
    {answer' : T → Q' → Bool} {goal' : T → Bool} {width : Nat → Nat} {stages : Nat} {p : ℝ}
    (input : T → S) (key : Q → Q') (flip : Bool)
    (ha : ∀ t q, answer' t (key q) = answer (input t) q)
    (hg : ∀ t, goal' t = Bool.xor flip (goal (input t)))
    (h : Achieves answer goal width stages p) :
    Achieves answer' goal' width stages p := by
  obtain ⟨B, finite, P, hP⟩ := h
  refine ⟨B, finite, P.rekey key flip, ?_⟩
  intro t
  have he : answer' t ∘ key = answer (input t) := funext (ha t)
  have hevent : (fun b => (P.rekey key flip).output b = goal' t) =
      (fun b => P.output b = goal (input t)) := by
    funext b
    apply propext
    rw [hg]
    change (Bool.xor flip (P.output b) = Bool.xor flip (goal (input t))) ↔ _
    cases flip <;> cases P.output b <;> cases goal (input t) <;> decide
  rw [Plan.rekey_state, he, hevent]
  exact hP (input t)

/-- UQ1 in the finite fixed-schedule bit-query model, stated as equality
of the achievable worst-case guarantees at every schedule. -/
theorem ordered_quantum_equivalence {n a : Nat} (G : SignedDAG n) (g : Transcript n → Bool)
    (hA : IsRank G g (topSystem n) a) (width : Nat → Nat) (stages : Nat) (p : ℝ) :
    Achieves (fun (s : CompatibleSystem G) (q : MonotoneQuestion G) => q.val s)
      (fun s => g (run s.table)) width stages p ↔
    Achieves (thresholdAnswer (a := a)) (fun i => i.val % 2 == 1) width stages p := by
  classical
  obtain ⟨states, _, hranks, hcuts, hlabel⟩ := ordered_rank_query_maps G g hA
  let flip := g (zeroTranscript n)
  constructor
  · intro h
    let key (q : MonotoneQuestion G) : Fin (a + 2) :=
      ⟨Classical.choose (hcuts q.val q.property),
        Nat.lt_succ_of_le (Classical.choose_spec (hcuts q.val q.property)).1⟩
    apply achieves_of_rekey states key flip _ _ h
    · exact fun i q => ((Classical.choose_spec (hcuts q.val q.property)).2 i).symm
    · intro i
      rw [(hlabel (states i)).2, hranks]
      change _ = Bool.xor flip (Bool.xor flip _)
      cases flip <;> cases (i.val % 2 == 1) <;> rfl
  · intro h
    let input (s : CompatibleSystem G) : Fin (a + 1) :=
      ⟨canonicalRank g s, Nat.lt_succ_of_le (hlabel s).1⟩
    let key (cut : Fin (a + 2)) : MonotoneQuestion G :=
      ⟨systemThreshold g cut.val, systemThreshold_monotone g cut.val⟩
    exact achieves_of_rekey input key flip (fun _ _ => rfl) (fun s => (hlabel s).2) h

end QuantumQuery

end NPOracle
