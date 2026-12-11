import Theoretical.Rank.SignedHistoryCompareTMModel
import Paper.CertificateVerifier

namespace NPOracle.SignedHistoryCompareTM

open Turing StateTransition

private abbrev step := TM2.step instructions
private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : Runs a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

local macro "compare_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,config,popAll,pushAll,plate,jump,halt,reject,
      goodCoordinate,Function.update,Option.isSome,Option.isNone,Option.getD] <;>
    congr <;> funext k <;> obtain ⟨b,k⟩ := k <;> cases b <;> cases k <;> rfl)

private theorem scan_cons (r : Row) (rows seen : List Row) (ok : Bool) :
    step (config (some .scan) ok (r::rows) seen) =
      some (config (some .scan) (ok && coord r.left r.right r.positive r.negative) rows (r::seen)) := by
  compare_step

private theorem scan_nil (seen : List Row) (ok : Bool) :
    step (config (some .scan) ok [] seen) = some (config (some .restore) ok [] seen) := by compare_step

private theorem restore_cons (r : Row) (rows seen : List Row) (ok : Bool) :
    step (config (some .restore) ok rows (r::seen)) = some (config (some .restore) ok (r::rows) seen) := by
  compare_step

private theorem restore_nil (rows : List Row) (ok : Bool) :
    step (config (some .restore) ok rows []) = some (config none ok rows []) := by compare_step

private theorem scan_all (rows seen : List Row) (ok : Bool) :
    Runs (config (some .scan) ok rows seen)
      (config (some .restore) (ok && rows.all (fun r => coord r.left r.right r.positive r.negative))
        [] (rows.reverse ++ seen)) (rows.length+1) := by
  induction rows generalizing seen ok with
  | nil => simpa using one (scan_nil seen ok)
  | cons r rows ih =>
    have run := follow (one (scan_cons r rows seen ok)) (ih (r::seen) (ok && coord r.left r.right r.positive r.negative))
    simpa [List.reverse_cons,List.append_assoc,Bool.and_assoc,Nat.add_left_comm,Nat.add_comm] using run

private theorem restore_all (rows seen : List Row) (ok : Bool) :
    Runs (config (some .restore) ok rows seen) (config none ok (seen.reverse ++ rows) []) (seen.length+1) := by
  induction seen generalizing rows with
  | nil => simpa using one (restore_nil rows ok)
  | cons r seen ih =>
    have run := follow (one (restore_cons r rows seen ok)) (ih (r::rows))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm,Nat.add_comm] using run

/-- Scan the signed comparison coordinate by coordinate, then restore all
four input tapes in their original order. The single bit in the register
is the signed order test. -/
theorem run_compare (rows : List Row) :
    Nonempty (EvalsToInTime machine.step (start rows) (some (final rows)) (2*rows.length+2)) := by
  change Runs (start rows) (final rows) _
  have h := follow (scan_all rows [] true)
    (restore_all [] (rows.reverse ++ []) (true && rows.all (fun r => coord r.left r.right r.positive r.negative)))
  have clock (n : Nat) : n+1+(n+1) = 2*n+2 := by omega
  simpa [start,final,clock] using h

theorem history_rows_signs {n : Nat} (S : CertificateVerifier.Signs n) (i : Fin n) (p q : History i) :
    (final (historyRows S i p q)).var.okay = CertificateVerifier.localTest S i p q := by
  simp [final,config,historyRows,CertificateVerifier.localTest,coord,Function.comp_def]

/-- The physical scan implements the exact local sign test of the original
rank verifier and restores the two histories and the two sign rows. -/
theorem run_history_compare {n : Nat} (S : CertificateVerifier.Signs n) (i : Fin n) (p q : History i) :
    let rows := historyRows S i p q
    Nonempty (EvalsToInTime machine.step (start rows) (some (final rows)) (2*i.val+2)) ∧
      (final rows).var.okay = CertificateVerifier.localTest S i p q := by
  simpa [historyRows] using And.intro (run_compare (historyRows S i p q)) (history_rows_signs S i p q)

end NPOracle.SignedHistoryCompareTM
