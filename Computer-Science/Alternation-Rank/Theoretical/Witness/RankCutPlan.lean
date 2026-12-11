import Theoretical.Witness.RankCutPlanModel
import Theoretical.Rank.RankProgramNP
import Theoretical.Rank.RankQueries
import Paper.MonotoneBatches

namespace NPOracle.RankCutPlan

open RankTruncation BitEmit TodaExistential.Timed

theorem cuts (a : Nat) : ∃ cut : Test a → Nat, realizes cut := by
  have h (q : Test a) := monotone_chain_cut q.answer q.preserves
  choose cut bound correct using h
  exact ⟨cut,fun q => ⟨bound q,correct q⟩⟩

theorem replay {a r m : Nat} {cut : Test a → Nat} (hc : realizes cut)
    (p : Plan a r m) (i : Fin (a+1)) (oracle : Nat → Bool)
    (ho : ∀ k, k ≤ a+1 → oracle k = decide (k ≤ i.val)) :
    eval cut oracle p = p.eval i := by
  have same (q : Test a) : oracle (cut q) = q.answer i :=
    (ho _ (hc q).1).trans ((hc q).2 i).symm
  induction p with
  | stop => rfl
  | batch qs next ih =>
    simp only [eval,MonotoneBatchPlan.eval,same]
    exact ih _

theorem parity (a r m : Nat) (cap : a+1 ≤ balancedCapacity r m) :
    ∃ p : Plan a r m, ∀ i, p.eval i = (i.val % 2 == 1) :=
  bounded_rank_search Fin.val (fun _ _ h => h) (fun k => k % 2 == 1)
    a r m (fun i => Nat.le_of_lt_succ i.isLt) cap

variable {A : Type} {s : A → List Bool} {D : A → Program}

/-- One total NP language handles all thresholds, including zero and
the always-false sentinel, independently of the chosen search budget. -/
theorem thresholds (M : Uniform s D) (valid : ∀ x, (D x).Valid) :
    ∃ O, InNP O ∧ ∀ x k, O (ThresholdEncoding.unary k ++ s x) ↔ (D x).reaches k := by
  have idx := Counts.index s
  have src := (Writes.input s).liftIndex
  have count := M.bits Prod.fst src idx
  obtain ⟨O,np,hO⟩ := np_on_inputs count (fun z : A × Nat => (D z.1).accepts z.2)
    (fun u e hw he => M.check (fun x => (u x).1) (src.pull u hw) (idx.pull u hw) e he)
  exact ⟨O,np,fun x k => (hO (x,k)).trans ((D x).correct (valid x) k)⟩

private theorem at_least {d : Program} {v k : Nat}
    (hr : IsRank d.graph d.output d.system v) : d.reaches k ↔ k ≤ v := by
  refine ⟨hr.2 k,fun hk => ?_⟩
  obtain ⟨_,_,levels⟩ := rank_levels hr
  have level := levels ⟨k,Nat.lt_succ_of_le hk⟩
  exact rank_monotone level.2.1 level.2.2.1

theorem uniform_search (M : Uniform s D) (valid : ∀ x, (D x).Valid) :
    Tests s (fun x => (D x).bottom) ∧
    ∃ O, InNP O ∧
      (∀ x k, O (ThresholdEncoding.unary k ++ s x) ↔ (D x).reaches k) ∧
      ∀ a r m, a+1 ≤ balancedCapacity r m →
        ∃ (p : Plan a r m) (cut : Test a → Nat), realizes cut ∧
          ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a →
            (D x).answer = Bool.xor (D x).bottom (eval cut (reply O (s x)) p) := by
  obtain ⟨O,np,hO⟩ := thresholds M valid
  refine ⟨M.bottom id (Writes.input s),O,np,hO,fun a r m cap => ?_⟩
  obtain ⟨p,hp⟩ := parity a r m cap
  obtain ⟨cut,hc⟩ := cuts a
  refine ⟨p,cut,hc,fun x v hr hv => ?_⟩
  let i : Fin (a+1) := ⟨v,Nat.lt_succ_of_le hv⟩
  have ho (k : Nat) (_ : k ≤ a+1) : reply O (s x) k = decide (k ≤ i.val) := by
    unfold reply BitOracleTime.characteristic
    exact decide_eq_decide.mpr ((hO x k).trans (at_least hr))
  rw [replay hc p i _ ho,hp]
  exact rank_output (valid x) hr

end NPOracle.RankCutPlan
