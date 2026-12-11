import Theoretical.Source.SupportCNFBridge

/-!
The exact upstream unary CNF encoding has only constant bits and key projections.
For positive key width, one shared three-NAND constant stage plus output wiring
therefore generates every encoded bit. This is a finite circuit construction,
not a claim about the running time of an arbitrary Lean serializer.
-/
namespace NuSeal.Exploration.SupportCNFBridge
open NuSeal.Compiler NuSeal.NandArithmetic

inductive BitSource (k : Nat) where
  | constant (b : Bool)
  | key (i : Fin k)
  deriving DecidableEq

def BitSource.eval {k : Nat} (key : Fin k → Bool) : BitSource k → Bool
  | .constant b => b
  | .key i => key i

/-- Exact doubled polarity, unary variable index, and literal separator. -/
def literalTemplate {k : Nat} (v : Nat) (s : BitSource k) : List (BitSource k) :=
  [s, s] ++ List.replicate (2 * v) (.constant true) ++ [.constant false, .constant true]

/-- A unit pin is represented by three identical literals plus a clause separator. -/
def pinTemplate {k : Nat} (v : Nat) (s : BitSource k) : List (BitSource k) :=
  literalTemplate v s ++ literalTemplate v s ++ literalTemplate v s ++
    [.constant true, .constant false]

 theorem literalTemplate_eval {k : Nat} (key : Fin k → Bool) (v : Nat) (s : BitSource k) :
    (literalTemplate v s).map (BitSource.eval key) =
      [s.eval key, s.eval key] ++ List.replicate (2 * v) true ++ [false, true] := by
  simp [literalTemplate, BitSource.eval]

 theorem pinTemplate_eval {k w : Nat} (key : Fin k → Bool) (v : Fin w) (s : BitSource k) :
    (pinTemplate v.val s).map (BitSource.eval key) =
      Complexity.SAT.Clause.encode (clause (pinClause v (s.eval key))) ++ [true, false] := by
  simp [pinTemplate, literalTemplate_eval, clause, pinClause, unitClause, literal,
    Complexity.SAT.Clause.encode_cons', List.append_assoc, BitSource.eval]

 theorem encode_eq_flatten (cs : Upstream.CNF) :
    Complexity.SAT.CNF.encode cs =
      (cs.map (fun c => Complexity.SAT.Clause.encode c ++ [true, false])).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [Complexity.SAT.CNF.encode, ih, List.append_assoc]

/-- The topology of this bit template is entirely independent of the runtime key. -/
def supportTemplate {r k : Nat} (f : Circuit (1 + r) k) : List (BitSource k) :=
  (Complexity.SAT.CNF.encode (formula
    (f.program.clauses ++ [pinClause (f.program.inputWire 0) false]))).map .constant ++
  (List.ofFn (fun i : Fin k => pinTemplate (f.output i).val (.key i))).flatten

 theorem supportTemplate_eval {r k : Nat} (f : Circuit (1 + r) k) (key : Fin k → Bool) :
    (supportTemplate f).map (BitSource.eval key) = Complexity.SAT.CNF.encode (supportCNF f key) := by
  have hp :
      ((List.ofFn (fun i : Fin k => pinTemplate (f.output i).val (.key i))).flatten).map
        (BitSource.eval key) =
      Complexity.SAT.CNF.encode (formula (List.ofFn (fun i : Fin k => pinClause (f.output i) (key i)))) := by
    rw [List.map_flatten, encode_eq_flatten]
    unfold formula
    simp only [List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    exact pinTemplate_eval key (f.output i) (.key i)
  have hc (bs : List Bool) : (bs.map (BitSource.constant (k := k))).map (BitSource.eval key) = bs := by
    simp [List.map_map, Function.comp_def, BitSource.eval]
  have hf : supportCNF f key =
      formula (f.program.clauses ++ [pinClause (f.program.inputWire 0) false]) ++
      formula (List.ofFn (fun i : Fin k => pinClause (f.output i) (key i))) := by
    exact List.map_append
  rw [hf, Complexity.SAT.CNF.encode_append]
  unfold supportTemplate
  rw [List.map_append, hc, hp]

 theorem clause_encode_length_bound {w : Nat} (c : Clause (Fin w)) :
    (Complexity.SAT.Clause.encode (clause c)).length ≤ 6 * w + 12 := by
  have h1 := c.first.wire.isLt
  have h2 := c.second.wire.isLt
  have h3 := c.third.wire.isLt
  simp [Complexity.SAT.Clause.length_encode, clause, literal]
  omega

 theorem formula_encode_length_bound {w : Nat} (cs : List (Clause (Fin w))) :
    (Complexity.SAT.CNF.encode (formula cs)).length ≤ cs.length * (6 * w + 14) := by
  induction cs with
  | nil => simp [formula]
  | cons c cs ih =>
    have hc := clause_encode_length_bound c
    simp only [formula, List.map_cons, Complexity.SAT.CNF.encode_cons,
      List.length_append, List.length_cons, List.length_nil] at *
    nlinarith

/-- This bounds the entire encoded output, including all separators and all pins. -/
 theorem supportCNF_encode_length_bound {r k : Nat} (f : Circuit (1 + r) k) (key : Fin k → Bool) :
    (Complexity.SAT.CNF.encode (supportCNF f key)).length ≤
      (3 * f.gates + 1 + k) * (6 * f.wires + 14) := by
  have h := formula_encode_length_bound (supportClauses f key)
  simpa only [supportCNF, supportClauses_length] using h

 theorem supportTemplate_length {r k : Nat} (f : Circuit (1 + r) k) (key : Fin k → Bool) :
    (supportTemplate f).length = (Complexity.SAT.CNF.encode (supportCNF f key)).length := by
  have h := congrArg List.length (supportTemplate_eval f key)
  simpa only [List.length_map] using h

 theorem supportTemplate_length_bound {r k : Nat} (f : Circuit (1 + r) k) :
    (supportTemplate f).length ≤ (3 * f.gates + 1 + k) * (6 * f.wires + 14) := by
  rw [supportTemplate_length f (fun _ => false)]
  exact supportCNF_encode_length_bound _ _

/-- Synthesize both constants from a real input: ¬x, NAND(x,¬x), NAND(1,1). -/
def constantStage {k : Nat} (hk : 0 < k) : NandProgram k (((k + 1) + 1) + 1) :=
  let x : Fin k := ⟨0, hk⟩
  let p₁ := NandProgram.step (.inputs k) x x
  let p₂ := NandProgram.step p₁ x.castSucc (Fin.last k)
  NandProgram.step p₂ (Fin.last (k + 1)) (Fin.last (k + 1))

 theorem constantStage_gates {k : Nat} (hk : 0 < k) : (constantStage hk).gates = 3 := rfl

 theorem constantStage_true {k : Nat} (hk : 0 < k) (key : Fin k → Bool) :
    (constantStage hk).eval key ((Fin.last (k + 1)).castSucc) = true := by
  simp only [constantStage, NandProgram.eval, Fin.lastCases_castSucc, Fin.lastCases_last]
  cases key ⟨0, hk⟩ <;> rfl

 theorem constantStage_false {k : Nat} (hk : 0 < k) (key : Fin k → Bool) :
    (constantStage hk).eval key (Fin.last ((k + 1) + 1)) = false := by
  simp only [constantStage, NandProgram.eval, Fin.lastCases_castSucc, Fin.lastCases_last]
  cases key ⟨0, hk⟩ <;> rfl

/-- Resolve a template bit using only output wiring after the shared constant stage. -/
def BitSource.wire {k : Nat} (hk : 0 < k) : BitSource k → Fin (((k + 1) + 1) + 1)
  | .constant true => (Fin.last (k + 1)).castSucc
  | .constant false => Fin.last ((k + 1) + 1)
  | .key i => (constantStage hk).inputWire i

 theorem BitSource.eval_wire {k : Nat} (hk : 0 < k) (key : Fin k → Bool) (s : BitSource k) :
    (constantStage hk).eval key (s.wire hk) = s.eval key := by
  cases s with
  | constant b => cases b <;> simp [wire, eval, constantStage_true, constantStage_false]
  | key i => exact NandProgram.eval_inputWire _ _ _

/-- Any finite constants/projections bit template is compiled by three NAND gates. -/
def templateCircuit {k : Nat} (hk : 0 < k) (template : List (BitSource k)) :
    Circuit k template.length :=
  ⟨((k + 1) + 1) + 1, constantStage hk, fun i => (template.get i).wire hk⟩

 theorem templateCircuit_gates {k : Nat} (hk : 0 < k) (template : List (BitSource k)) :
    (templateCircuit hk template).gates = 3 := rfl

 theorem templateCircuit_eval {k : Nat} (hk : 0 < k) (template : List (BitSource k))
    (key : Fin k → Bool) :
    List.ofFn ((templateCircuit hk template).eval key) = template.map (BitSource.eval key) := by
  change List.ofFn (fun i => (constantStage hk).eval key ((template.get i).wire hk)) = _
  simp only [BitSource.eval_wire]
  change List.ofFn ((BitSource.eval key) ∘ template.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- A genuine NAND circuit from runtime key bits to every upstream CNF encoding bit. -/
def supportEncodingCircuit {r k : Nat} (f : Circuit (1 + r) k) (hk : 0 < k) :
    Circuit k (supportTemplate f).length := templateCircuit hk (supportTemplate f)

 theorem supportEncodingCircuit_eval {r k : Nat} (f : Circuit (1 + r) k)
    (hk : 0 < k) (key : Fin k → Bool) :
    List.ofFn ((supportEncodingCircuit f hk).eval key) =
      Complexity.SAT.CNF.encode (supportCNF f key) := by
  rw [supportEncodingCircuit, templateCircuit_eval, supportTemplate_eval]

 theorem supportEncodingCircuit_gates {r k : Nat} (f : Circuit (1 + r) k) (hk : 0 < k) :
    (supportEncodingCircuit f hk).gates = 3 := rfl

 theorem supportEncodingCircuit_wires {r k : Nat} (f : Circuit (1 + r) k) (hk : 0 < k) :
    (supportEncodingCircuit f hk).wires = k + 3 := rfl

 theorem supportCNF_encode_length_key_independent {r k : Nat} (f : Circuit (1 + r) k)
    (key other : Fin k → Bool) :
    (Complexity.SAT.CNF.encode (supportCNF f key)).length =
      (Complexity.SAT.CNF.encode (supportCNF f other)).length := by
  rw [← supportTemplate_length f key, supportTemplate_length f other]

 theorem supportTemplate_length_bound_inputs_gates {r k : Nat} (f : Circuit (1 + r) k) :
    (supportTemplate f).length ≤
      (3 * f.gates + 1 + k) * (6 * (1 + r + f.gates) + 14) := by
  have h := supportTemplate_length_bound f
  have hw : f.wires = 1 + r + f.gates := f.program.wire_count
  simpa only [hw] using h

end NuSeal.Exploration.SupportCNFBridge
