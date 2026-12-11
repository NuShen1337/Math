import Theoretical.Machines.Core.HistoryCompilerModel
import Theoretical.Machines.Core.HistoryFlag
import Theoretical.Machines.BitOracle.NPProgramBridge

namespace NPOracle.BitOracleReplay

open RankTruncation BitEmit BitOracleTime RawSATBatch SATQueryCertificate TodaExistential.Timed

variable (M : Machine) {c p : Polynomial Nat} (G : Graphs c p) (S : Generator)

theorem program_clock (h : SignsClock G) : OracleMachine.Clock (program M G S) := by
  obtain ⟨word,_⟩ := read_frame (s := seed c.eval) (w := Sigma.fst)
    (r := fun z => List.ofFn z.2) (Writes.input _)
  refine ⟨word.length.eval p,h,?_,?_⟩
  · intro X s u v src data
    exact Batch.result_writer M src data true
  · intro X s u i r src _ data
    have flag := Batch.history_flag M src data
    have queryBits := Batch.result_writer M src data false
    exact Writes.branch flag (queryBits.map (g := S.generate) ⟨_,rfl⟩) (Writes.fixed _ [])

theorem program_query (O : List Bool → Prop) (red : ∀ w, CircuitSATGeneratorTM.SAT (S.generate w) ↔ O w)
    (w : List Bool) (t : Transcript (c.eval w.length)) (i : Fin (p.eval w.length)) (h : History i) :
    (program M G S w t).system CircuitSATGeneratorTM.SAT i h ↔
    let cfg := replay M (beforeInput w t) (List.ofFn h)
    (M.queryAt cfg).isSome = true ∧ O (query M cfg) := by
  have no : ¬CircuitSATGeneratorTM.SAT [] := by
    simp [CircuitSATGeneratorTM.SAT,ThresholdEncoding.readUnary]
  simp only [OracleMachine.system,program]
  split <;> simp_all only [true_and,Bool.not_eq_true,Bool.false_eq_true,false_and]

end NPOracle.BitOracleReplay
