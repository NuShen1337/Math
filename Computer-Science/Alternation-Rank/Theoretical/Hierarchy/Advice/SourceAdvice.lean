import Theoretical.Hierarchy.Advice.SourceAdviceCombine

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Source

open BitEmit RawSATBatch BinaryResidue BitOracleTime BitOracleCount AdaptiveSATBlocks

variable (S : Source) (P : AdviceTable)

variable {X : Type} {src : X → List Bool} {n : X → Nat}

theorem asks (x : ∀ a, Transcript (n a)) (hx : Writes src (fun a => List.ofFn (x a)))
    (t : ∀ a, Transcript (S.coins.eval (n a))) (ht : Writes src (fun a => List.ofFn (t a))) :
    Writes src (fun a => (S.ask (x a) (t a)).val) := by
  refine ((hx.pair ht).map (g := S.gen.generate) ⟨_,rfl⟩).eq fun a => ?_
  exact (S.ask_exact _ _).symm

theorem certify_writer (x : ∀ a, Transcript (n a))
    (data : ∀ a, Transcript (S.adviceSize P (n a))) (b : X → Bool)
    (ev : ∀ a, Transcript (S.proofSize P (n a)))
    (hn : Counts src n) (hx : Writes src (fun a => List.ofFn (x a)))
    (ha : Writes src (fun a => List.ofFn (data a))) (hb : Tests src b)
    (he : Writes src (fun a => List.ofFn (ev a))) :
    Tests src (fun a => S.certify P (x a) (data a) (b a) (ev a)) := by
  let r := fun a => copies (n a)
  let k := fun a => S.cap (n a)
  let d := fun a => readPair (m := S.seedBits (n a)) (n := P.length (k a)) (data a)
  have cap : Counts src k := hn.eval (RandomQuery.bound S.gen S.coins)
  have l := (copies_writer hn).mul (hn.eval S.coins)
  obtain ⟨seeds,table⟩ := Writes.blocks (n := fun a => P.length (k a)) (bits := data) l ha
  refine combine_writer hn (cap.eval P.proofSize)
    (fun a i => P.check (k a) (d a).2 (S.ask (x a) (S.seeds (n a) (d a).1 i)).val)
    b hb ev he ?_
  intro _ _ guess proof
  have tape := Writes.subrow (m := fun z : Rows r => r z.1) ((hn.eval S.coins).row r)
    (bits := fun z => (d z.1).1) (seeds.row r) (fun z => z.2) (Counts.column src r)
  have query := S.asks (n := fun z : Rows r => n z.1) (fun z => x z.1) (hx.row r)
    (fun z => S.seeds (n z.1) (d z.1).1 z.2) tape
  exact P.check_writer (cap.row r) (fun z => (d z.1).2) (table.row r) query guess _ proof

theorem two_sided {L : List Bool → Prop} (hs : S.Reduces L) (ok : P.Correct parityLanguage) :
    TwoSidedAdvice L :=
  advice_of_tests (d := S.adviceSize P) (k := S.proofSize P) (fun _ => S.certify P)
    (S.sizes P) (S.certify_writer P) (S.valid P hs ok)

/-- The existence of the reduction tapes does not supply a verifier
for free. The composed machine writes each query, reads its own row,
checks its witness and counts the votes before returning one bit. -/
theorem ph_advice (h : InBPPNPBatch parityLanguage) {L : List Bool → Prop} (hl : InPH L) :
    TwoSidedAdvice L := by
  obtain ⟨R,hr⟩ := of_ph hl
  obtain ⟨B,ok⟩ := AdviceTable.obtain_table (Uniform.two_sided h)
  exact R.two_sided B hr ok

end NPOracle.TodaExistential.Timed.PaddedBatch.Source
