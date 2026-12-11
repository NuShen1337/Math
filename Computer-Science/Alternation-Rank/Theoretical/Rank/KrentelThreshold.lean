import Theoretical.Rank.KrentelCompare

namespace NPOracle.Krentel

open BitEmit BitOracleTime BitOracleReplay ProjectionBucket RankTruncation
  TodaExistential.Timed SATQueryCertificate BitQuerySubstitution

variable (M : Machine)

theorem record_threshold {D : List Bool → Program} (U : Uniform id D)
    {b : List Bool → Nat} (hb : Counts id b) :
    ∃ K, InNP K ∧ ∀ w (i : Fin (2^b w)), K (ThresholdEncoding.unary i.val ++ w) ↔
      ∃ x, Certified (D w).system x ∧ i.val < binaryValue (padded M w (b w) x) := by
  let r := fun w => 2^b w
  let s := rowInput id r
  let good := fun (a : Rows r) (e : Transcript (D a.1).recordBits) =>
    (D a.1).recordAccepts e ∧ a.2.val <
      binaryValue (padded M a.1 (b a.1) ((D a.1).recordVector e))
  have timed : ∀ {X : Type} {t : X → List Bool} (u : X → Rows r)
      (e : ∀ x, Transcript (D (u x).1).recordBits), Writes t (fun x => s (u x)) →
      Writes t (fun x => List.ofFn (e x)) → Checks t (fun x => good (u x) (e x)) := by
    intro X t u e src he
    let v := fun x => (u x).1
    have word := ((Writes.input id).row r).pull u src
    have ok := U.record_check v word e he
    have hx := U.record_vector v word e he
    have len := hb.pull v word
    have data := padded_writer M word len (fun x => (D (v x)).recordVector (e x)) hx
    exact ok.and (above_writer len _ data (fun x => (u x).2) ((Counts.column id r).pull u src))
  obtain ⟨K,np,hK⟩ := np_on_inputs (U.record_length.row r) good timed
  refine ⟨K,np,fun w i => (hK ⟨w,i⟩).trans ?_⟩
  constructor
  · rintro ⟨e,h,lt⟩
    exact ⟨_,((D w).record_iff _).mp ⟨e,h,rfl⟩,lt⟩
  · rintro ⟨x,h,lt⟩
    obtain ⟨e,ok,rfl⟩ := ((D w).record_iff x).mpr h
    exact ⟨e,ok,lt⟩

theorem guarded_threshold (time : Polynomial Nat) {L : List Bool → Prop}
    (np : InNP L) {b : List Bool → Nat} (hb : Counts id b) :
    ∃ K, InNP K ∧ ∀ w (i : Fin (2^b w)), K (ThresholdEncoding.unary i.val ++ w) ↔
      ∃ x, Certified (guarded M L w (time.eval w.length)) x ∧
        i.val < binaryValue (padded M w (b w) x) := by
  obtain ⟨S,red⟩ := sat_reduction np
  let B : List Bool → OracleMachine := fun w =>
    { q := time.eval w.length
      graph := ⟨fun _ _ => True,fun _ _ => True⟩
      output := fun _ => false
      ask := fun _ h =>
        let cfg := replay M w (List.ofFn h)
        if (M.queryAt cfg).isSome then S.generate (BitOracleReplay.query M cfg) else [] }
  have timed : OracleMachine.Timed id B := by
    refine ⟨(Writes.input id).length.eval time,?_,?_,?_⟩
    · intro X s u i j _ _ _
      have yes : Checks s (fun _ => True) := (Tests.fixed _ true).check (by simp)
      exact ⟨yes,yes⟩
    · intro X s u v _ _
      exact Tests.fixed _ false
    · intro X s u i h src _ data
      have q := Batch.result_writer M src data false
      exact Writes.branch (Batch.history_flag M src data)
        (q.map (g := S.generate) ⟨_,rfl⟩) (Writes.fixed _ [])
  obtain ⟨V,size,U,eq⟩ := OracleMachine.uniform id B sat_in_np timed
  obtain ⟨K,hK,h⟩ := record_threshold M U hb
  refine ⟨K,hK,fun w i => ?_⟩
  have same : (B w).system CircuitSATGeneratorTM.SAT = guarded M L w (time.eval w.length) := by
    funext j y
    apply propext
    have no : ¬CircuitSATGeneratorTM.SAT [] := by
      simp [CircuitSATGeneratorTM.SAT,ThresholdEncoding.readUnary]
    simp only [OracleMachine.system,B,guarded]
    split <;> simp_all only [true_and,Bool.not_eq_true,Bool.false_eq_true,false_and]
  have a := h w i
  rw [eq w,same] at a
  exact a

end NPOracle.Krentel
