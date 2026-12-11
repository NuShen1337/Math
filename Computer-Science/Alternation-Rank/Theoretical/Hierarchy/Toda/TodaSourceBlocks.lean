import Theoretical.Hierarchy.Toda.TodaSourceBlocksModel
import Theoretical.Hierarchy.Toda.TodaSource
import Theoretical.Hierarchy.Toda.TodaBooleanBlocks

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Source

open RawSATBatch BinaryResidue BitOracleTime Function

theorem guesses_onto (n k : Nat) : Surjective (readGuesses n k) :=
  Decode.rows_onto _ (Decode.pair_onto Decode.one_onto (Decode.bits_onto _))

variable {n k : Nat}

theorem combine_eq (test : Fin (copies n) → Bool → Transcript k → Bool)
    (b : Bool) (u : Transcript (copies n * (1+k))) :
    combine (n := n) test b u = true ↔
      majority (fun i => (readGuesses n k u i).1) = b ∧
        ∀ i, test i (readGuesses n k u i).1 (readGuesses n k u i).2 = true := by
  simp only [combine,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,true_implies]

theorem combine_iff {V : Type} [Nonempty V] (test : Fin (copies n) → Bool → Transcript k → V → Bool)
    (r : Transcript (copies n))
    (ok : ∀ i b, (∃ w, ∀ v, test i b w v = true) ↔ b = r i) (b : Bool) :
    (∃ u, ∀ v, combine (n := n) (k := k) (fun i z w => test i z w v) b u = true) ↔
      b = majority r := by
  constructor
  · rintro ⟨u,hu⟩
    have h := fun v => (combine_eq _ _ _).mp (hu v)
    have eq : (fun i => (readGuesses n k u i).1) = r :=
      funext fun i => (ok i _).mp ⟨_,fun v => (h v).2 i⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    exact (h v).1.symm.trans (congrArg (fun s => majority s) eq)
  · intro hb
    choose w hw using fun i => (ok i (r i)).mpr rfl
    obtain ⟨u,hu⟩ := guesses_onto n k (fun i => (r i,w i))
    refine ⟨u,fun v => (combine_eq _ _ _).mpr ?_⟩
    rw [hu]
    exact ⟨hb.symm,fun i => hw i v⟩

theorem direct_iff (test : Fin (copies n) → Bool → Transcript k → Bool) (r : Transcript (copies n))
    (ok : ∀ i b, (∃ w, test i b w = true) ↔ b = r i) (b : Bool) :
    (∃ u, combine (n := n) (k := k) test b u = true) ↔ b = majority r := by
  simpa only [forall_const] using
    combine_iff (n := n) (fun i z w (_ : Unit) => test i z w) r (by simpa only [forall_const]) b

theorem checked_iff (test : Fin (copies n) → Bool → Transcript k → Transcript k → Bool)
    (r : Transcript (copies n))
    (ok : ∀ i b, (∃ w, ∀ v, test i b w v = true) ↔ b = r i) (b : Bool) :
    (∃ u, ∀ v, combine (n := n) (k := k) (fun i z w =>
      test i z w (Decode.rows (copies n) (Decode.bits k) v i)) b u = true) ↔
      b = majority r := by
  refine combine_iff (n := n) (fun i z w v =>
    test i z w (Decode.rows (copies n) (Decode.bits k) v i)) r (fun i z => ?_) b
  refine Iff.trans (exists_congr fun w => ?_) (ok i z)
  constructor
  · intro h y
    obtain ⟨v,hv⟩ := Decode.rows_onto (copies n) (Decode.bits_onto k) (fun _ => y)
    simpa only [hv] using h v
  · exact fun h _ => h _

end NPOracle.TodaExistential.Timed.PaddedBatch.Source
