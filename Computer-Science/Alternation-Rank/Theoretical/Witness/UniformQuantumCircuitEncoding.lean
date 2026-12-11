import Theoretical.Witness.UniformQuantumCircuitModel
import Mathlib.GroupTheory.Perm.Sign

namespace NPOracle.OracleDiagonal.UniformQuantumCircuit

open QuantumQuery.GateCircuit QuantumOracleCircuit

theorem readOrder_complete (n : Nat) (order : Equiv.Perm (Fin n)) :
    ∃ raw, readOrder n raw = some order := by
  induction order using Equiv.Perm.swap_induction_on' with
  | one => exact ⟨[], rfl⟩
  | mul_swap order i j _ ih =>
      obtain ⟨raw, exactOrder⟩ := ih
      refine ⟨(i.val, j.val) :: raw, ?_⟩
      change readOrder n ((i.val, j.val) :: raw) = some ((Equiv.swap i j).trans order)
      simp [readOrder, i.isLt, j.isLt, exactOrder]

private theorem list_parser_complete {α β : Type} (parse : α → Option β)
    (complete : ∀ b, ∃ a, parse a = some b) (ys : List β) :
    ∃ xs : List α, xs.mapM parse = some ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons b rest ih =>
    obtain ⟨a, first⟩ := complete b
    obtain ⟨tail, last⟩ := ih
    exact ⟨a :: tail, by simp [first, last]⟩

variable {G V : Type} [Encodable G] [Encodable V] (library : Library G)

private theorem readGate_complete (wires : Nat) (call : Call library wires) :
    ∃ raw : GateCode, readGate library wires raw = some call := by
  obtain ⟨g, order, fits⟩ := call
  obtain ⟨swaps, decoded⟩ := readOrder_complete wires order
  exact ⟨(Encodable.encode g, swaps), by
    simp [readGate, Encodable.encodek, decoded, fits]⟩

private theorem readKind_complete (kind : QueryKind V) :
    ∃ raw : Option Nat, readKind raw = some kind := by
  cases kind with
  | direct => exact ⟨none, rfl⟩
  | verifier code => exact ⟨some (Encodable.encode code), by simp [readKind, Encodable.encodek]⟩

private theorem readBatch_complete (wires : Nat) (stage : Stage library V wires) :
    ∃ raw : BatchCode, readBatch library wires raw = some stage := by
  obtain ⟨⟨width, addressBits, fits, order⟩, kind, gates⟩ := stage
  obtain ⟨swaps, decoded⟩ := readOrder_complete wires order
  obtain ⟨query, selected⟩ := readKind_complete kind
  obtain ⟨rawGates, parsed⟩ := list_parser_complete _ (readGate_complete library wires) gates
  exact ⟨(width, addressBits, swaps, query, rawGates), by simp [readBatch, fits, decoded, selected, parsed]⟩

private theorem readOutput_encode {wires : Nat} (o : Option (Fin wires)) :
    readOutput wires (o.map Fin.val) = some o := by
  cases o with
  | none => rfl
  | some i => simp [readOutput, i.isLt]

/-- Every well-formed fixed gate circuit and register layout has an
encoding read by the uniform circuit parser. -/
theorem readCircuit_complete (description : (wires : Nat) × Program library V wires) :
    ∃ raw : CircuitCode, readCircuit library raw = some description := by
  obtain ⟨wires, ⟨input, prepare, stages, output⟩⟩ := description
  obtain ⟨before, load⟩ := list_parser_complete _ (readGate_complete library wires) prepare
  obtain ⟨batches, loadBatches⟩ := list_parser_complete _ (readBatch_complete library wires) stages
  refine ⟨(wires, List.ofFn input, before, batches, output.map Fin.val), ?_⟩
  simp [readCircuit, load, loadBatches, readOutput_encode, List.getElem_ofFn]

end NPOracle.OracleDiagonal.UniformQuantumCircuit
