import Theoretical.Source.SupportCNFBridgeEncoding

/-!
A padded generator works for every key width, including zero. Its extra real
input wire is used solely to synthesize constants and does not change the
primitive, the key, or the generated support CNF. The output is independent of
that seed bit. A caller may supply either Boolean value, e.g. one literal false.
-/
namespace NuSeal.Exploration.SupportCNFBridge
open NuSeal.Compiler NuSeal.NandArithmetic

/-- Last real input supplies the constant synthesis seed; original key inputs persist. -/
def seededConstantStage (k : Nat) : NandProgram (k + 1) ((((k + 1) + 1) + 1) + 1) :=
  let x : Fin (k + 1) := Fin.last k
  let p₁ := NandProgram.step (.inputs (k + 1)) x x
  let p₂ := NandProgram.step p₁ x.castSucc (Fin.last (k + 1))
  NandProgram.step p₂ (Fin.last ((k + 1) + 1)) (Fin.last ((k + 1) + 1))

 theorem seededConstantStage_gates (k : Nat) : (seededConstantStage k).gates = 3 := rfl

 theorem seededConstantStage_true {k : Nat} (input : Fin (k + 1) → Bool) :
    (seededConstantStage k).eval input ((Fin.last ((k + 1) + 1)).castSucc) = true := by
  simp only [seededConstantStage, NandProgram.eval, Fin.lastCases_castSucc, Fin.lastCases_last]
  cases input (Fin.last k) <;> rfl

 theorem seededConstantStage_false {k : Nat} (input : Fin (k + 1) → Bool) :
    (seededConstantStage k).eval input (Fin.last (((k + 1) + 1) + 1)) = false := by
  simp only [seededConstantStage, NandProgram.eval, Fin.lastCases_castSucc, Fin.lastCases_last]
  cases input (Fin.last k) <;> rfl

def BitSource.seededWire {k : Nat} : BitSource k → Fin ((((k + 1) + 1) + 1) + 1)
  | .constant true => (Fin.last ((k + 1) + 1)).castSucc
  | .constant false => Fin.last (((k + 1) + 1) + 1)
  | .key i => (seededConstantStage k).inputWire i.castSucc

 theorem BitSource.eval_seededWire {k : Nat} (input : Fin (k + 1) → Bool) (s : BitSource k) :
    (seededConstantStage k).eval input s.seededWire = s.eval (fun i => input i.castSucc) := by
  cases s with
  | constant b => cases b <;> simp [seededWire, eval, seededConstantStage_true, seededConstantStage_false]
  | key i => exact NandProgram.eval_inputWire _ _ _

/-- One additional real seed input repairs the constant-generation arity at k=0. -/
def supportEncodingCircuitSeeded {r k : Nat} (f : Circuit (1 + r) k) :
    Circuit (k + 1) (supportTemplate f).length :=
  ⟨(((k + 1) + 1) + 1) + 1, seededConstantStage k,
    fun i => ((supportTemplate f).get i).seededWire⟩

/-- Arbitrary seed values give the very same original-key support CNF encoding. -/
 theorem supportEncodingCircuitSeeded_eval {r k : Nat} (f : Circuit (1 + r) k)
    (input : Fin (k + 1) → Bool) :
    List.ofFn ((supportEncodingCircuitSeeded f).eval input) =
      Complexity.SAT.CNF.encode (supportCNF f (fun i => input i.castSucc)) := by
  change List.ofFn (fun i => (seededConstantStage k).eval input
    (((supportTemplate f).get i).seededWire)) = _
  simp only [BitSource.eval_seededWire]
  change List.ofFn ((BitSource.eval (fun i => input i.castSucc)) ∘ (supportTemplate f).get) = _
  rw [← List.map_ofFn, List.ofFn_get, supportTemplate_eval]

 theorem supportEncodingCircuitSeeded_eval_lastCases {r k : Nat} (f : Circuit (1 + r) k)
    (key : Fin k → Bool) (seed : Bool) :
    List.ofFn ((supportEncodingCircuitSeeded f).eval (Fin.lastCases seed key)) =
      Complexity.SAT.CNF.encode (supportCNF f key) := by
  rw [supportEncodingCircuitSeeded_eval]
  simp

 theorem supportEncodingCircuitSeeded_eval_append {r k : Nat} (f : Circuit (1 + r) k)
    (key : Fin k → Bool) (seed : Bool) :
    List.ofFn ((supportEncodingCircuitSeeded f).eval (Fin.append key (fun _ : Fin 1 => seed))) =
      Complexity.SAT.CNF.encode (supportCNF f key) := by
  rw [supportEncodingCircuitSeeded_eval]
  congr 2
  funext i
  change Fin.append key (fun _ : Fin 1 => seed) (i.castAdd 1) = key i
  exact Fin.append_left _ _ _

 theorem supportEncodingCircuitSeeded_gates {r k : Nat} (f : Circuit (1 + r) k) :
    (supportEncodingCircuitSeeded f).gates = 3 := rfl

 theorem supportEncodingCircuitSeeded_wires {r k : Nat} (f : Circuit (1 + r) k) :
    (supportEncodingCircuitSeeded f).wires = k + 4 := rfl

end NuSeal.Exploration.SupportCNFBridge
