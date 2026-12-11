import Theoretical.Hierarchy.Advice.AdviceTableModel
import Theoretical.Hierarchy.Toda.TodaDecode
import Theoretical.Machines.BitOracle.BitBlockRows
import Theoretical.Hierarchy.Advice.CertifiedOracleChecker

namespace NPOracle.TodaExistential.Timed

open BitOracleTime BitEmit SATQueryCertificate BinaryResidue AdaptiveSATBlocks OracleDecision

namespace AdviceTable

open RawSATBatch

variable {L : List Bool → Prop} {P : AdviceTable}

theorem obtain_table (h : TwoSidedAdvice L) : ∃ P : AdviceTable, P.Correct L := by
  obtain ⟨a,p,V,ok⟩ := h
  exact ⟨⟨a,p,V⟩,ok⟩

private theorem shorten {n m : Nat} (h : n ≤ m) (x : Transcript m) :
    (List.ofFn x).take n = List.ofFn (padCoinPrefix h x) := by
  apply List.ext_getElem
  · simp [min_eq_left h]
  · intro i left right
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    rfl

private theorem extend {n m : Nat} (h : n ≤ m) (x : Transcript n) :
    ∃ y : Transcript m, (List.ofFn y).take n = List.ofFn x := by
  have onto : Function.Surjective (padCoinPrefix h) :=
    PaddedBatch.Decode.front_onto h (PaddedBatch.Decode.bits_onto n)
  obtain ⟨y,rfl⟩ := onto x
  exact ⟨y,shorten h y⟩

theorem exists_exact (ok : P.Correct L) (m : Nat) : ∃ a, P.Exact L m a := by
  choose row cert using ok
  have ext (i : Fin (m+1)) := extend (nat_polynomial_eval_monotone P.advice (Nat.le_of_lt_succ i.isLt))
    (row i.val)
  choose data fills using ext
  let a : P.RowsAt m := fun k =>
    let pair : Fin (m+1) × Fin (P.advice.eval m) := finProdFinEquiv.symm k
    data pair.1 pair.2
  have read (i : Fin (m+1)) :
      readTable (m := m+1) (n := P.advice.eval m) a i = data i := by
    funext j
    simp [readTable,a]
  refine ⟨a,fun w h b => ?_⟩
  have honest := cert w.length w.get b
  rw [List.ofFn_get] at honest
  have e := nat_polynomial_eval_monotone P.proofSize h
  rw [← honest]
  have filled : (List.ofFn (data ⟨w.length,Nat.lt_succ_of_le h⟩)).take (P.advice.eval w.length) =
      List.ofFn (row w.length) := fills ⟨w.length,Nat.lt_succ_of_le h⟩
  simp only [check,dite_eq_left h,read,filled,decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨padCoinPrefix e y,by rw [← shorten e]; exact hy⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := extend e x
    exact ⟨y,by rw [hy]; exact hx⟩

theorem Exact.strong {m : Nat} {a : P.RowsAt m} (ok : P.Exact L m a) :
    NoConflictingAnswers (P.check m a) := by
  intro w yes no h
  by_cases fit : w.length ≤ m
  · apply Bool.eq_false_iff.mpr
    intro e
    have bad := ((ok w fit true).mp ⟨yes,h⟩).trans ((ok w fit false).mp ⟨no,e⟩).symm
    contradiction
  · simp [check,fit]

variable {X : Type} {s w : X → List Bool} {m : X → Nat} {b : X → Bool}

theorem check_writer (P : AdviceTable) (hm : Counts s m)
    (a : ∀ x, P.RowsAt (m x)) (ha : Writes s (fun x => List.ofFn (a x)))
    (hw : Writes s w) (hb : Tests s b)
    (y : ∀ x, P.ProofAt (m x)) (hy : Writes s (fun x => List.ofFn (y x))) :
    Tests s (fun x => P.check (m x) (a x) (w x) (b x) (y x)) := by
  refine Writes.decideCases (hw.length.le hm) ?_ ?_
  · let B := {x // (w x).length ≤ m x}
    let i := fun x : B => (⟨(w x.val).length,Nat.lt_succ_of_le x.property⟩ : Fin (m x.val+1))
    have row := Writes.subrow (m := fun x : B => m x.val+1)
      ((hm.eval P.advice).reindex Subtype.val) (bits := fun x => a x.val)
      (ha.reindex Subtype.val) i (hw.length.reindex Subtype.val)
    have r := row.take ((hw.length.eval P.advice).reindex Subtype.val)
    have e := (hy.take (hw.length.eval P.proofSize)).reindex (fun x : B => x.val)
    have src := (hw.reindex Subtype.val).pair
      (r.pair ((hb.reindex Subtype.val).append e))
    have out := src.map (g := P.verifier.generate) ⟨_,rfl⟩
    exact (out.equalWord (Writes.fixed _ [true])).eq fun x => by
      simp only [check,dite_eq_left x.property]
      rfl
  · exact (Tests.fixed _ false).eq fun x => by simp only [check,dite_eq_right x.property]

end AdviceTable

end NPOracle.TodaExistential.Timed
