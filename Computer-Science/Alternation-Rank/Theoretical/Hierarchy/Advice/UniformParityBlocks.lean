import Theoretical.Hierarchy.Advice.UniformParityBlocksModel
import Theoretical.Hierarchy.Advice.UniformParityTapes

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks PaddedBatch

attribute [local irreducible] coins slots degreeBound

variable (P : AdviceTable)

private theorem pair_onto (r k : Nat) :
    Function.Surjective (@readPair r k) :=
  Decode.pair_onto (Decode.bits_onto r) (Decode.bits_onto k)

theorem table_onto (r k : Nat) :
    Function.Surjective (@readTable r k) :=
  Decode.rows_onto r (Decode.bits_onto k)

theorem noConflict_iff (m : Nat) (a : P.RowsAt m) :
    (∀ v, noConflict P m a v = true) ↔ NoConflictingAnswers (P.check m a) := by
  constructor
  · intro all w y z yes
    by_cases fit : w.length ≤ m
    · obtain ⟨x,hx⟩ := Decode.address_onto m ⟨w,fit⟩
      obtain ⟨u,hu⟩ := pair_onto _ _ (y,z)
      obtain ⟨v,hv⟩ := pair_onto _ _ (x,u)
      have h := all v
      simpa only [noConflict,hv,hx,hu,yes,Bool.true_and,Bool.not_eq_true'] using h
    · simp [AdviceTable.check,fit]
  · intro strong v
    have h (w : List Bool) (y z : P.ProofAt m) :
        (!(P.check m a w true y && P.check m a w false z)) = true := by
      cases e : P.check m a w true y with
      | false => rfl
      | true => rw [strong w y z e]; rfl
    exact h _ _ _

private theorem join {r k : Nat} (test : Fin r → Transcript k → Bool) :
    (∃ p : Transcript (r*k), (List.ofFn (fun i => test i (readTable p i))).all id = true) ↔
      ∀ i, ∃ y, test i y = true := by
  constructor
  · rintro ⟨p,hp⟩ i
    simp only [List.all_eq_true,List.mem_ofFn] at hp
    exact ⟨readTable p i,hp _ ⟨i,rfl⟩⟩
  · intro h
    choose f hf using h
    obtain ⟨p,hp⟩ := table_onto _ _ f
    refine ⟨p,?_⟩
    simp only [hp,List.all_eq_true,List.mem_ofFn]
    rintro _ ⟨i,rfl⟩
    exact hf i

theorem allPaths_iff (m : Nat) (a : P.RowsAt m) (w : List Bool) (b : Bool)
    (t : Transcript (publicBits P m w.length)) :
    (∃ p, allPaths P m a w b t p = true) ↔
    ∀ i : Fin (copies P m w.length), Pass P m a w b (readTable t i) :=
  join (fun i : Fin (copies P m w.length) => pathOK P m a w b (readTable t i))

theorem accepted_iff (m : Nat) (w : List Bool) (b : Bool) (t : Transcript (publicBits P m w.length)) :
    Accepted P m w b t ↔ ∃ a, Survives P m a w b (readTable t) := by
  let n := copies P m w.length * pathLength P m w.length
  let d := P.proofSize.eval m
  constructor
  · rintro ⟨u,hu⟩
    let pair := readPair (m := P.length m) (n := d+n) u
    let q := readPair (m := d) (n := n) pair.2
    simp only [matrix,Bool.and_eq_true] at hu
    have both := (hu (fun _ => false)).1
    refine ⟨pair.1,(noConflict_iff P m _).mp (fun v => (hu v).2),⟨q.1,both.1⟩,?_⟩
    exact (allPaths_iff P _ _ _ _ _).mp ⟨q.2,both.2⟩
  · rintro ⟨a,strong,⟨y,hy⟩,all⟩
    obtain ⟨p,hp⟩ := (allPaths_iff P m a w b t).mpr all
    obtain ⟨s,hs⟩ := pair_onto d n (y,p)
    obtain ⟨u,hu⟩ := pair_onto (P.length m) (d+n) (a,s)
    refine ⟨u,fun v => ?_⟩
    simp only [matrix,hu,hs,hy,hp,(noConflict_iff P m a).mpr strong v,Bool.true_and]

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
