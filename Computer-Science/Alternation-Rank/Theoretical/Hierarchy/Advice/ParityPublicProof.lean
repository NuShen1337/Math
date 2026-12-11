import Theoretical.Hierarchy.Advice.PublicProofTable

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  coins slots degreeBound

variable {P : AdviceTable} {cap : Polynomial Nat}

private theorem unanimous {m : Nat} (single : ∀ a, NoConflictingAnswers (P.check m a))
    (w : List Bool) (b : Bool) (t : Transcript (publicBits P m w.length))
    (u : Transcript (proverBits P m w.length))
    (h : matrix P m w b t u (fun _ => false) = true) : Accepted P m w b t := by
  refine ⟨u,fun v => ?_⟩
  have yes (a : P.RowsAt m) (q) := (noConflict_iff P m a).mpr (single a) q
  simp only [matrix,yes,Bool.and_true] at h ⊢
  exact h

private theorem blocks_sound (P : AdviceTable) (m n : Nat) :
    ∃ t : Transcript (publicBits P m n), ∀ (w : List Bool) (e : w.length = n) (b : Bool),
      Accepted P m w b (e.symm ▸ t) → b = characteristic parityLanguage w := by
  obtain ⟨ts,hs⟩ := common P m n
  obtain ⟨t,eq⟩ := table_onto _ _ ts
  refine ⟨t,fun w e b h => ?_⟩
  subst n
  rw [accepted_iff,eq] at h
  obtain ⟨a,ha⟩ := h
  exact (hs a w rfl b ha).trans
    (Bool.eq_iff_iff.mpr (@decide_eq_true_iff (parityLanguage w) (Classical.propDecidable _))).symm

/-- For a machine single-valued on every advice table, a path
certificate needs no additional universal conflict check. Individual
bad tables can still be undefined on arbitrary inputs. -/
theorem covering (ok : P.Correct parityLanguage)
    (single : ∀ m a, NoConflictingAnswers (P.check m a)) :
    ∃ R : AdviceTable, R.Correct parityLanguage ∧ ShiftBatch.Covering R parityLanguage := by
  obtain ⟨p,hp⟩ := covers
  obtain ⟨hd,hk,-⟩ := matrix_clock P p
  refine ShiftBatch.covering_of_tests
    (d := fun n => publicBits P (p.eval n) n) (k := fun n => proverBits P (p.eval n) n)
    hd hk (fun w b t u => matrix P (p.eval w.length) w b t u (fun _ => false)) ?_ ?_ ?_
  · intro X s w b t y hw hb ht hy
    have m := hw.length.eval p
    have k := m.eval P.proofSize
    have n := (m.add (Counts.constant s 1)).add (k.add k)
    have z := Writes.digits n (fun _ _ => false) (Tests.fixed _ false)
    exact matrix_writer P m hw hb t ht y hy (fun _ _ => false) z
  · intro w t
    obtain ⟨u,hu⟩ := always_accepts ok hp w t
    have eq : characteristic parityLanguage w = wordCircuitParity w :=
      Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.propDecidable _))
    rw [eq]
    exact ⟨u,hu _⟩
  · intro n
    obtain ⟨t,hs⟩ := blocks_sound P (p.eval n) n
    refine ⟨t,fun w e b u hu => ?_⟩
    subst n
    exact hs w rfl b (unanimous (single _) _ _ _ _ hu)

open PrefixSearch

theorem restart_single (h : InBPPNPBatch parityLanguage) (ok : P.Correct parityLanguage)
    (single : ∀ m a, NoConflictingAnswers (P.check m a)) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := by
  obtain ⟨R,exactRow,all⟩ := covering ok single
  exact ShiftBatch.restart h exactRow all

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
