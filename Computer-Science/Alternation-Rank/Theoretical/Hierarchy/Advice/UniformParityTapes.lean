import Theoretical.Hierarchy.Advice.UniformParityCertificate
import Theoretical.Hierarchy.Advice.TimedAdvice

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

attribute [local irreducible] coins slots degreeBound

variable (P : AdviceTable)

private def bad {m : Nat} (a : P.RowsAt m) (w : List Bool) (t : Transcript (coins w.length)) :=
  let c := completedAnswer (P.check m a)
  c w ≠ wordCircuitParity w ∧ run w c t = true

private theorem half {m : Nat} (a : P.RowsAt m) (w : List Bool) :
    2 * eventCount (Transcript (coins w.length)) (bad P a w) ≤ Fintype.card (Transcript (coins w.length)) := by
  let c := completedAnswer (P.check m a)
  by_cases h : c w = wordCircuitParity w
  · have e (t) : ¬bad P a w t := fun b => b.1 h
    simp [eventCount,e]
  · refine le_trans ?_ (wrong_count w c h)
    exact Nat.mul_le_mul (by decide) (eventCount_mono (fun _ e => e.2))

private def move {u v : Nat} (e : u = v) (t : Transcript (coins v)) :
    Transcript (coins u) := e.symm ▸ t

private theorem shifted {n m : Nat} (a : P.RowsAt m) (w : List Bool) (e : w.length = n) :
    2 * eventCount (Transcript (coins n)) (fun t => bad P a w (move e t)) ≤
      Fintype.card (Transcript (coins n)) := by
  subst n
  exact half P a w

private theorem at_size {n m : Nat} (a : P.RowsAt m) (w : List Bool) (e : w.length = n)
    (ts : Fin (copies P m n) → Transcript (coins n)) :
    (∃ j, ¬bad P a w (move e (ts j))) → ∀ b,
      Survives P m a w b (e.symm ▸ ts) → b = wordCircuitParity w := by
  subst n
  rintro ⟨j,h⟩ b ⟨strong,start,all⟩
  by_contra wrong
  exact h ⟨(completed_answer_agrees _ strong start.choose_spec).trans_ne wrong,
    sound_path strong start _ (all j)⟩

/-- The same list must invalidate every false claim, including those of
partial, single-valued verifiers. No totality assumption on guessed rows. -/
theorem common (m n : Nat) :
    ∃ ts : Fin (copies P m n) → Transcript (coins n),
    ∀ a (w : List Bool) (e : w.length = n) b,
      Survives P m a w b (e.symm ▸ ts) → b = wordCircuitParity w := by
  let I := P.RowsAt m × Transcript n
  let errs := fun (p : I) (t : Transcript (coins n)) =>
    bad P p.1 (List.ofFn p.2) (move List.length_ofFn t)
  have card : Fintype.card I < 2 ^ copies P m n := by
    simp only [I,Fintype.card_prod,AdviceTable.RowsAt,Transcript,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool,← pow_add,copies]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨ts,works⟩ := fixed_tapes_avoid _ card errs (fun p => shifted P p.1 _ List.length_ofFn)
  refine ⟨ts,fun a w e => at_size P a w e ts ?_⟩
  subst n
  have changeWord (u : List Bool) (eq : u = w) (len : u.length = w.length) :
      (∃ j, ¬bad P a u (move len (ts j))) → (∃ j, ¬bad P a w (ts j)) := by
    subst u
    exact id
  exact changeWord (List.ofFn w.get) (List.ofFn_get w) List.length_ofFn (works (a,w.get))

theorem all_true {m : Nat} {a : P.RowsAt m} (ok : P.Exact parityLanguage m a) (w : List Bool)
    (fits : w.length ≤ m) (fitq : ∀ t i, (query w t i).length ≤ m)
    (ts : Fin (copies P m w.length) → Transcript (coins w.length)) :
    Survives P m a w (wordCircuitParity w) ts := by
  have yes := (ok w fits (wordCircuitParity w)).mpr
    (Bool.eq_iff_iff.mpr (@decide_eq_true_iff (parityLanguage w) (Classical.propDecidable _))).symm
  exact ⟨ok.strong,yes,fun i => accepts ok (ts i) (fitq (ts i))⟩

theorem combined (h : InBPPNPBatch parityLanguage) :
    ∃ (P : AdviceTable) (cap : Polynomial Nat), P.Correct parityLanguage ∧ Covers cap.eval ∧
    ∀ n, ∃ ts : Fin (copies P (cap.eval n) n) → Transcript (coins n),
    ∀ (w : List Bool) (e : w.length = n) b,
      (∃ a, Survives P (cap.eval n) a w b (e.symm ▸ ts)) ↔ b = wordCircuitParity w := by
  obtain ⟨B,ok⟩ := AdviceTable.obtain_table (PaddedBatch.Uniform.two_sided h)
  obtain ⟨cap,good⟩ := covers
  refine ⟨B,cap,ok,good,fun n => ?_⟩
  obtain ⟨ts,valid⟩ := common B (cap.eval n) n
  obtain ⟨row,hrow⟩ := AdviceTable.exists_exact ok (cap.eval n)
  refine ⟨ts,fun w e b => ⟨fun ⟨a,hs⟩ => valid a w e b hs,fun hb => ?_⟩⟩
  subst n b
  exact ⟨row,all_true B hrow w (good w).1 (good w).2 ts⟩

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
