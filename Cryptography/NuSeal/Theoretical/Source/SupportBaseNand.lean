import Theoretical.Source.SupportPublicSource
import Theoretical.Source.FixedNormalizationCircuit

/-! Actual NAND normalization after the incidence table. The normalizer reuses
the full table's outputs, adds three gates, and has one public output width.
This file composes exact evaluation equations without inspecting any witness. -/
set_option maxRecDepth 8000
namespace NuSeal.Exploration.SupportBaseNand
open NandArithmetic SupportPublicSource

noncomputable abbrev tableWidth {r k : Nat} (f : Circuit (1+r) k) (t : Nat) := rows f t*columns f t
noncomputable abbrev matrixWidth {r k : Nat} (f : Circuit (1+r) k) (t : Nat) := (index f t)^2*(index f t)^2

noncomputable def normalizer {r k : Nat} (f : Circuit (1+r) k) (t : Nat) :
    Circuit (tableWidth f t) (matrixWidth f t) :=
  FixedNormalizationCircuit.circuit (rows f t) (columns f t) (threshold f t)
    (rows_pos f t) (cover f (fun _=>false) t).threshold_pos
    (cover f (fun _=>false) t).threshold_le_columns

@[simp] theorem normalizer_gates {r k : Nat} (f : Circuit (1+r) k) (t : Nat) :
    (normalizer f t).gates=3 := FixedNormalizationCircuit.circuit_gates _ _ _ _ _ _

noncomputable def circuit {r k : Nat} (f : Circuit (1+r) k) (t : Nat)
    (table : Circuit (k+1) (tableWidth f t)) : Circuit (k+1) (matrixWidth f t) :=
  table.comp (normalizer f t)

@[simp] theorem circuit_gates {r k : Nat} (f : Circuit (1+r) k) (t : Nat)
    (table : Circuit (k+1) (tableWidth f t)) :
    (circuit f t table).gates=table.gates+3 := by simp [circuit]

/-- The exact physical gate bound including the three normalizer gates. -/
theorem circuit_gates_le {r k : Nat} (f : Circuit (1+r) k) (t : Nat)
    (table : Circuit (k+1) (tableWidth f t)) (A j : Nat)
    (h : table.gates≤A*(f.gates+f.wires+k+2)^j) :
    (circuit f t table).gates≤(A+3)*(f.gates+f.wires+k+2)^j := by
  have hp : 1≤(f.gates+f.wires+k+2)^j := Nat.one_le_pow _ _ (by omega)
  rw [circuit_gates]
  nlinarith

/-- The incidence circuit and the public wiring normalizer compose pointwise. -/
theorem circuit_eval {r k : Nat} (f : Circuit (1+r) k) (t : Nat)
    (table : Circuit (k+1) (tableWidth f t))
    (heval : ∀ input : Fin (k+1) → Bool, table.eval input=
      FixedNormalizationSource.encode (cover f (fun j=>input j.castSucc) t))
    (input : Fin (k+1) → Bool) (row col : Fin ((index f t)^2)) :
    FixedNormalizationCircuit.boolInt
      ((circuit f t table).eval input (finProdFinEquiv (row,col))) =
      matrix f (fun j=>input j.castSucc) t row col := by
  rw [circuit,Circuit.eval_comp,heval]
  exact FixedNormalizationSource.source_circuit_eval
    (cover f (fun j=>input j.castSucc) t) (rows_pos f t) row col

/-- Full output count is polynomial whenever the independently proved index is. -/
theorem output_polynomial (t : Nat) :
    ∃ C d : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k),
      matrixWidth f t≤C*(f.gates+f.wires+k+2)^d := by
  obtain ⟨C,d,h⟩ := SupportPublicSource.index_polynomial t
  refine ⟨C^4,4*d,fun r k f=>?_⟩
  have hp := Nat.pow_le_pow_left (h r k f) 4
  change (index f t)^2*(index f t)^2≤_
  calc
    (index f t)^2*(index f t)^2=(index f t)^4 := by ring
    _≤(C*(f.gates+f.wires+k+2)^d)^4 := hp
    _=C^4*(f.gates+f.wires+k+2)^(4*d) := by rw [mul_pow,←pow_mul,Nat.mul_comm d 4]

end NuSeal.Exploration.SupportBaseNand
#print axioms NuSeal.Exploration.SupportBaseNand.circuit_eval
#print axioms NuSeal.Exploration.SupportBaseNand.output_polynomial
