import Theoretical.Compiler.CompilerExpansion

/-!
# Fixed evaluator graph with descriptor bits as data, and secret-only extraction

The graph never depends on the descriptor value. Every descriptor bit, both
constant wires, and the accepting output are pinned by explicit original unit
clauses. The graph is ordinary supplied syntax, not a structure carrying any
assumed correctness or security theorem. Relating a primitive's unsupplied
machine/serialization to this common graph remains an external coding proof.
-/
namespace NuSeal.Compiler

/-- The actual location of an original input after every appended NAND gate. -/
def NandProgram.inputWire {n m : Nat} (p : NandProgram n m) : Fin n → Fin m :=
  match p with
  | .inputs _ => id
  | .step prev _ _ => fun i => (prev.inputWire i).castSucc

theorem NandProgram.eval_inputWire {n m : Nat} (p : NandProgram n m)
    (x : Fin n → Bool) (i : Fin n) : p.eval x (p.inputWire i) = x i := by
  induction p with
  | inputs => rfl
  | step prev left right ih => simp [eval, inputWire, ih]

theorem NandProgram.inputView_inputWire {n m : Nat} (p : NandProgram n m)
    (a : Fin m → Bool) (i : Fin n) : p.inputView a i = a (p.inputWire i) := by
  induction p with
  | inputs => rfl
  | step prev left right ih => exact ih (fun j => a j.castSucc)

/-- A common graph for descriptor, secret, and two constants; topology and output
wire do not contain or depend on the particular descriptor. -/
structure EvaluatorGraph (descriptionBits secretBits wires : Nat) where
  program : NandProgram (descriptionBits + (secretBits + 2)) wires
  output : Fin wires

def descriptorSlot {s a : Nat} (i : Fin s) : Fin (s + (a + 2)) := i.castAdd (a + 2)
def secretSlot {s a : Nat} (i : Fin a) : Fin (s + (a + 2)) := (i.castAdd 2).natAdd s
def zeroSlot (s a : Nat) : Fin (s + (a + 2)) := (Fin.natAdd a (0 : Fin 2)).natAdd s
def oneSlot (s a : Nat) : Fin (s + (a + 2)) := (Fin.natAdd a (1 : Fin 2)).natAdd s

def evaluatorInputs {s a : Nat} (code : Fin s → Bool) (x : Fin a → Bool) :
    Fin (s + (a + 2)) → Bool :=
  Fin.append code (Fin.append x (fun i : Fin 2 => i.val == 1))

def secretInputs {s a : Nat} (all : Fin (s + (a + 2)) → Bool) : Fin a → Bool :=
  fun i => all (secretSlot i)

@[simp] theorem evaluatorInputs_descriptor {s a : Nat} (code : Fin s → Bool)
    (x : Fin a → Bool) (i : Fin s) : evaluatorInputs code x (descriptorSlot i) = code i := by
  simp [evaluatorInputs, descriptorSlot, Fin.append]

@[simp] theorem evaluatorInputs_secret {s a : Nat} (code : Fin s → Bool)
    (x : Fin a → Bool) (i : Fin a) : evaluatorInputs code x (secretSlot i) = x i := by
  simp [evaluatorInputs, secretSlot, Fin.append]

@[simp] theorem evaluatorInputs_zero {s a : Nat} (code : Fin s → Bool)
    (x : Fin a → Bool) : evaluatorInputs code x (zeroSlot s a) = false := by
  simp [evaluatorInputs, zeroSlot, Fin.append]

@[simp] theorem evaluatorInputs_one {s a : Nat} (code : Fin s → Bool)
    (x : Fin a → Bool) : evaluatorInputs code x (oneSlot s a) = true := by
  simp [evaluatorInputs, oneSlot, Fin.append]

/-- Code is public unit-pin data; it does not change a single NAND gate. -/
def EvaluatorGraph.pinned {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) : PinnedProgram (s + (a + 2)) m where
  program := g.program
  output := g.output
  pins := List.ofFn (fun i => (g.program.inputWire (descriptorSlot i), code i)) ++
    [(g.program.inputWire (zeroSlot s a), false), (g.program.inputWire (oneSlot s a), true)]

def EvaluatorGraph.eval {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (x : Fin a → Bool) : Bool :=
  g.program.eval (evaluatorInputs code x) g.output

theorem EvaluatorGraph.pin_count {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) : (g.pinned code).pins.length = s + 2 := by
  simp [pinned]

theorem EvaluatorGraph.common_clause_count {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) :
    (g.pinned code).clauses.length = 3 * g.program.gates + s + 3 := by
  rw [PinnedProgram.clauses_length, g.pin_count]
  simp only [pinned]
  omega

/-- The public parameter family is fixed before descriptor values are known. -/
theorem EvaluatorGraph.parameters_code_independent {s a m : Nat}
    (g : EvaluatorGraph s a m) (code other : Fin s → Bool) (N : Nat) :
    (g.pinned code).compilerParameters N = (g.pinned other).compilerParameters N := by
  unfold PinnedProgram.compilerParameters
  rw [g.common_clause_count code, g.common_clause_count other]

theorem EvaluatorGraph.packed_accepts {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (x : Fin a → Bool) (hx : g.eval code x = true) :
    (g.pinned code).Accepts (evaluatorInputs code x) := by
  constructor
  · intro pair hp
    simp only [pinned, List.mem_append, List.mem_ofFn, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with ⟨i, rfl⟩ | rfl | rfl <;>
      simp [pinned, NandProgram.eval_inputWire]
  · exact hx

/-- An accepting full assignment is forced to contain the exact public code
and constants, so it is reconstructible from its extracted secret slots. -/
theorem EvaluatorGraph.accepting_inputs_canonical {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (all : Fin (s + (a + 2)) → Bool)
    (ha : (g.pinned code).Accepts all) : evaluatorInputs code (secretInputs all) = all := by
  have hdesc : ∀ i : Fin s, all (descriptorSlot i) = code i := by
    intro i
    have h := ha.1 (g.program.inputWire (descriptorSlot i), code i) (by
      simp only [pinned, List.mem_append, List.mem_ofFn]
      exact Or.inl ⟨i, rfl⟩)
    simpa only [pinned, NandProgram.eval_inputWire] using h
  have hzero : all (zeroSlot s a) = false := by
    have h := ha.1 (g.program.inputWire (zeroSlot s a), false) (by simp [pinned])
    simpa only [pinned, NandProgram.eval_inputWire] using h
  have hone : all (oneSlot s a) = true := by
    have h := ha.1 (g.program.inputWire (oneSlot s a), true) (by simp [pinned])
    simpa only [pinned, NandProgram.eval_inputWire] using h
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change evaluatorInputs code (secretInputs all) (descriptorSlot j) = all (descriptorSlot j)
    rw [evaluatorInputs_descriptor]
    exact (hdesc j).symm
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact evaluatorInputs_secret code (secretInputs all) k
    · by_cases hk : k = 0
      · subst k
        change evaluatorInputs code (secretInputs all) (zeroSlot s a) = all (zeroSlot s a)
        rw [evaluatorInputs_zero]
        exact hzero.symm
      · have hk1 : k = 1 := by apply Fin.ext; have := k.isLt; simp at *; omega
        subst k
        change evaluatorInputs code (secretInputs all) (oneSlot s a) = all (oneSlot s a)
        rw [evaluatorInputs_one]
        exact hone.symm

theorem EvaluatorGraph.accepting_secret_evaluates {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (all : Fin (s + (a + 2)) → Bool)
    (ha : (g.pinned code).Accepts all) : g.eval code (secretInputs all) = true := by
  unfold eval
  rw [g.accepting_inputs_canonical code all ha]
  exact ha.2

noncomputable def EvaluatorGraph.Fwd {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool) :
    (g.pinned code).GeneratedAnswer N :=
  (g.pinned code).RawFwd N bits (evaluatorInputs code x)

noncomputable def EvaluatorGraph.Ext {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (z : (g.pinned code).GeneratedAnswer N) : Fin a → Bool :=
  secretInputs ((g.pinned code).RawExt N bits z)

theorem EvaluatorGraph.Fwd_complete {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool)
    (hx : g.eval code x = true) :
    (g.pinned code).RawComp N bits (g.Fwd code N bits x) :=
  (g.pinned code).RawFwd_complete N bits _ (g.packed_accepts code x hx)

/-- Original statement shape: fixed code Q, public tape rho, and every valid
short answer imply Q accepts the extracted secret input. -/
theorem EvaluatorGraph.every_answer_Ext {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (z : (g.pinned code).GeneratedAnswer N) (hz : (g.pinned code).RawComp N bits z) :
    g.eval code (g.Ext code N bits z) = true :=
  g.accepting_secret_evaluates code _ ((g.pinned code).raw_every_answer_Ext N bits z hz)

theorem EvaluatorGraph.Ext_Fwd {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool) :
    g.Ext code N bits (g.Fwd code N bits x) = x := by
  unfold Ext Fwd
  rw [PinnedProgram.RawExt_RawFwd]
  funext i
  exact evaluatorInputs_secret code x i

noncomputable def EvaluatorGraph.ScalarFwd {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool) :
    (g.pinned code).ScalarAnswer N :=
  (g.pinned code).RawScalarFwd N bits (evaluatorInputs code x)

noncomputable def EvaluatorGraph.ScalarExt {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (v : (g.pinned code).ScalarAnswer N) : Fin a → Bool :=
  secretInputs ((g.pinned code).RawScalarExt N bits v)

theorem EvaluatorGraph.ScalarFwd_complete {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool)
    (hx : g.eval code x = true) :
    (g.pinned code).RawScalarComp N bits (g.ScalarFwd code N bits x) :=
  (g.pinned code).RawScalarFwd_complete N bits _ (g.packed_accepts code x hx)

/-- Fully expanded Gv=t mod q with the original integer norm gives a secret-only
accepting input for this fixed public descriptor on every public tape. -/
theorem EvaluatorGraph.scalar_every_answer_Ext {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool)
    (v : (g.pinned code).ScalarAnswer N) (hv : (g.pinned code).RawScalarComp N bits v) :
    g.eval code (g.ScalarExt code N bits v) = true :=
  g.accepting_secret_evaluates code _
    ((g.pinned code).raw_scalar_every_answer_Ext N bits v hv)

theorem EvaluatorGraph.ScalarExt_ScalarFwd {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) (x : Fin a → Bool) :
    g.ScalarExt code N bits (g.ScalarFwd code N bits x) = x := by
  unfold ScalarExt ScalarFwd
  rw [PinnedProgram.RawScalarExt_RawScalarFwd]
  funext i
  exact evaluatorInputs_secret code x i

/-- Exact compiler search bridge in the source's Q(code, secret) interface,
with generated modulus/radius and the actually parsed public raw tape. -/
theorem EvaluatorGraph.scalar_comp_iff_accepts {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (bits : List Bool) :
    (∃ v : (g.pinned code).ScalarAnswer N, (g.pinned code).RawScalarComp N bits v) ↔
      ∃ x : Fin a → Bool, g.eval code x = true := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨g.ScalarExt code N bits v, g.scalar_every_answer_Ext code N bits v hv⟩
  · rintro ⟨x, hx⟩
    exact ⟨g.ScalarFwd code N bits x, g.ScalarFwd_complete code N bits x hx⟩

end NuSeal.Compiler
