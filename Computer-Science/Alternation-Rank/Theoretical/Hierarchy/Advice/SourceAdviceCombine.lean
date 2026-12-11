import Theoretical.Hierarchy.Advice.SourceAdviceModel
import Theoretical.Hierarchy.Advice.AdviceTests
import Theoretical.Hierarchy.Toda.TodaSourceBlocks

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Source

open BitEmit RawSATBatch BinaryResidue BitOracleTime BitOracleCount AdaptiveSATBlocks

variable (S : Source) (P : AdviceTable)


theorem valid {L : List Bool → Prop} (hs : S.Reduces L) (ok : P.Correct parityLanguage) :
    S.Valid P L := by
  intro n
  obtain ⟨s,wins⟩ := S.simultaneous hs n
  obtain ⟨rows,hr⟩ := AdviceTable.exists_exact ok (S.cap n)
  obtain ⟨seed,he⟩ := S.seeds_onto n s
  have hp : Function.Surjective (@readPair (S.seedBits n) (P.length (S.cap n))) :=
    Decode.pair_onto (Decode.bits_onto _) (Decode.bits_onto _)
  obtain ⟨a,ha⟩ := hp (seed,rows)
  refine ⟨a, fun x b => ?_⟩
  simp only [certify,ha,he]
  refine (direct_iff (n := n) (k := P.proofSize.eval (S.cap n))
    (fun i => P.check (S.cap n) rows (S.ask x (s i)).val) (fun i => S.reply x (s i))
    (fun i y => ?_) b).trans (iff_of_eq (congrArg (b = ·) (wins x)))
  rw [hr _ (S.ask x (s i)).property]
  have eq (w : List Bool) : characteristic parityLanguage w = wordCircuitParity w :=
    Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.propDecidable _))
  rw [eq]
  rfl

variable {X : Type} {src : X → List Bool} {n k : X → Nat}

theorem rounds_writer (hn : Counts src n) :
    Counts src (fun a => TodaExistential.rounds (n a)) :=
  (Counts.constant src 8).mul (hn.add (Counts.constant src 4))

theorem copies_writer (hn : Counts src n) : Counts src (fun a => copies (n a)) :=
  (Counts.constant src 2).mul (rounds_writer hn)

theorem sizes (hn : Counts src n) :
    Counts src (fun a => S.adviceSize P (n a)) ∧ Counts src (fun a => S.proofSize P (n a)) := by
  have cap := hn.eval (RandomQuery.bound S.gen S.coins)
  have c := copies_writer hn
  exact ⟨(c.mul (hn.eval S.coins)).add
    ((cap.add (Counts.constant src 1)).mul (cap.eval P.advice)),
    c.mul ((Counts.constant src 1).add (cap.eval P.proofSize))⟩

theorem combine_writer (hn : Counts src n) (hk : Counts src k)
    (test : ∀ x, Fin (copies (n x)) → Bool → Transcript (k x) → Bool)
    (b : X → Bool) (hb : Tests src b)
    (ev : ∀ x, Transcript (copies (n x) * (1+k x))) (he : Writes src (fun x => List.ofFn (ev x)))
    (ht : let r := fun x => copies (n x)
          let f := fun z : Rows r => readGuesses (n z.1) (k z.1) (ev z.1) z.2
          Tests (rowInput src r) (fun z => (f z).1) →
          Writes (rowInput src r) (fun z => List.ofFn (f z).2) →
          Tests (rowInput src r) (fun z => test z.1 z.2 (f z).1 (f z).2)) :
    Tests src (fun x => combine (n := n x) (test x) (b x) (ev x)) := by
  let r := fun x => copies (n x)
  let f := fun x => readGuesses (n x) (k x) (ev x)
  have data := Writes.subrow (m := fun z : Rows r => r z.1)
    (((Counts.constant src 1).add hk).row r) (bits := fun z => ev z.1)
    (he.row r) (fun z => z.2) (Counts.column src r)
  obtain ⟨one,proof⟩ := Writes.blocks (n := fun z : Rows r => k z.1) (Counts.constant _ 1) data
  have guess : Tests (rowInput src r) (fun z => (f z.1 z.2).1) :=
    Tests.digit (f := fun z : Rows r =>
      (readPair (m := 1) (n := k z.1) (readTable (ev z.1) z.2)).1) one
      (fun _ => 0) (Counts.constant _ 0)
  have check := ht guess proof
  have copies := copies_writer hn
  have count := copies.filter (fun a i => (f a i).1) guess
  have out := ((rounds_writer hn).lt count).beq hb
  have all := Tests.every copies (fun a i => test a i (f a i).1 (f a i).2) check
  refine (out.and all).same fun a => Bool.eq_iff_iff.mpr ?_
  rw [combine_eq]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  rfl

end NPOracle.TodaExistential.Timed.PaddedBatch.Source
