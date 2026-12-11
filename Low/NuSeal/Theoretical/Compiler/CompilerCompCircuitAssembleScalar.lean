import Theoretical.Compiler.CompilerCompCircuitAssembleColumns

set_option backward.isDefEq.respectTransparency false

/-! # Shared signed-column output to the exact integer scalar matrix and target -/
noncomputable section
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler CompilerMixing RingEncoding
open scoped BigOperators

def Shape.scalarRows (p : Shape) : Nat := p.rows*256
def Shape.scalarColumns (p : Shape) : Nat := p.columns*256
def Shape.fields (p : Shape) : Nat := p.scalarRows*(p.scalarColumns+1)
def Shape.outputBits (p : Shape) : Nat := p.fields*(p.w+1)

/-- Matrix row/degree followed by scalar column, with target in the last slot. -/
def field (p : Shape) (i : Fin p.rows) (k : Fin 256) (j : Fin (p.scalarColumns+1)) : Fin p.fields :=
  finProdFinEquiv (finProdFinEquiv (i,k),j)

def scalarWord (p : Shape) [Fact (1 < p.q)] (plan : Plan p)
    (i : Fin p.rows) (k : Fin 256) (j : Fin (p.scalarColumns+1)) : Circuit p.inputs (p.w+1) :=
  Fin.lastCases (Circuit.select (slot p i (Fin.last p.columns) k))
    (fun col =>
      let jl : Fin p.columns × Fin 256 := finProdFinEquiv.symm col
      scalarEntryCircuit (q := p.q) (by decide) (raw p plan.zero) (raw p plan.one) p.w
        (fun d b => slot p i jl.1.castSucc d b) k jl.2) j

/-- Every scalar matrix entry and target coefficient, including cross-degree action. -/
def scalarStage (p : Shape) [Fact (1 < p.q)] (plan : Plan p) : Circuit p.inputs p.outputBits :=
  Circuit.bundle (fun out =>
    let fb : Fin p.fields × Fin (p.w+1) := finProdFinEquiv.symm out
    let rc : Fin p.scalarRows × Fin (p.scalarColumns+1) := finProdFinEquiv.symm fb.1
    let ik : Fin p.rows × Fin 256 := finProdFinEquiv.symm rc.1
    (scalarWord p plan ik.1 ik.2 rc.2).mapOutput (fun _ : Fin 1 => fb.2))

theorem scalarStage_word (p : Shape) [Fact (1 < p.q)] (plan : Plan p) (y : Fin p.inputs → Bool)
    (i : Fin p.rows) (k : Fin 256) (j : Fin (p.scalarColumns+1)) :
    (fun b => (scalarStage p plan).eval y (finProdFinEquiv (field p i k j,b))) =
      (scalarWord p plan i k j).eval y := by
  funext b
  simp only [scalarStage, field, Circuit.eval_bundle, Equiv.symm_apply_apply,
    Circuit.eval_mapOutput, Function.comp_def]

/-- Exact canonical integer representatives, using the actual quotient scalar map. -/
def scalarValue (p : Shape) [Fact (1 < p.q)]
    (A : Matrix (Fin p.rows) (Fin (p.columns+1)) (Rq p.q 256))
    (i : Fin p.rows) (k : Fin 256) (j : Fin (p.scalarColumns+1)) : Nat :=
  Fin.lastCases (coeffEquiv (by decide) (A i (Fin.last p.columns)) k).val
    (fun col =>
      let jl : Fin p.columns × Fin 256 := finProdFinEquiv.symm col
      (coeffEquiv (by decide) (A i jl.1.castSucc * AdjoinRoot.root (modulus p.q 256)^jl.2.val) k).val) j

theorem scalarWord_value (p : Shape) [Fact (1 < p.q)] (plan : Plan p)
    (y : Fin p.inputs → Bool) (hz : y (raw p plan.zero) = false) (ho : y (raw p plan.one) = true)
    (hfit : p.q ≤ 2^p.w)
    (ha : ∀ i j k, wordValue (y ∘ slot p i j k) < p.q)
    (A : Matrix (Fin p.rows) (Fin (p.columns+1)) (Rq p.q 256))
    (hA : ∀ i j k, (wordValue (y ∘ slot p i j k) : ZMod p.q) = coeffEquiv (by decide) (A i j) k)
    (i : Fin p.rows) (k : Fin 256) (j : Fin (p.scalarColumns+1)) :
    wordValue ((scalarWord p plan i k j).eval y) = scalarValue p A i k j := by
  refine Fin.lastCases ?_ (fun col => ?_) j
  · simp only [scalarWord, scalarValue, Fin.lastCases_last, Circuit.eval_select]
    have h := congrArg ZMod.val (hA i (Fin.last p.columns) k)
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (ha i (Fin.last p.columns) k)] using h
  · simp only [scalarWord, scalarValue, Fin.lastCases_castSucc]
    exact scalarEntryCircuit_value (by decide) (raw p plan.zero) (raw p plan.one) p.w _ _ _
      y hz ho hfit _ (fun d => hA i _ d)

def finalStage (p : Shape) [Fact (1 < p.q)] (plan : Plan p) : Circuit p.inputs p.outputBits :=
  (signStage p plan).comp (scalarStage p plan)

/-- Real composition of the two final NAND stages, not an output oracle. -/
theorem finalStage_value (p : Shape) [Fact (1 < p.q)] (plan : Plan p)
    (x : Fin p.base → Bool) (a : State p)
    (hz : x plan.zero = false) (ho : x plan.one = true) (hfit : p.q ≤ 2^p.w)
    (ha : ∀ c, wordValue (a c) < p.q)
    (A : Matrix (Fin p.rows) (Fin (p.columns+1)) (Rq p.q 256))
    (hA : ∀ i j k, (wordValue (a (cell p i j k)) : ZMod p.q) = coeffEquiv (by decide) (A i j) k)
    (i : Fin p.rows) (k : Fin 256) (j : Fin (p.scalarColumns+1)) :
    wordValue (fun b => (finalStage p plan).eval (input p x a) (finProdFinEquiv (field p i k j,b))) =
      scalarValue p (signedAugmented p plan x A) i k j := by
  have hq : 0 < p.q := lt_trans Nat.zero_lt_one (Fact.out : 1 < p.q)
  simp only [finalStage, Circuit.eval_comp]
  rw [scalarStage_word]
  apply scalarWord_value p plan _ (by simpa only [signStage_raw, input_raw] using hz)
    (by simpa only [signStage_raw, input_raw] using ho) hfit
  · intro i j k
    exact signStage_lt p plan x a ho hq hfit ha i j k
  · intro i j k
    exact signStage_cast p plan x a ho hfit ha A hA i j k

/-- The complete scalar bit output, in row-major matrix-plus-target layout. -/
def scalarBits (p : Shape) [Fact (1 < p.q)]
    (A : Matrix (Fin p.rows) (Fin (p.columns+1)) (Rq p.q 256)) : Fin p.outputBits → Bool :=
  fun out =>
    let fb : Fin p.fields × Fin (p.w+1) := finProdFinEquiv.symm out
    let rc : Fin p.scalarRows × Fin (p.scalarColumns+1) := finProdFinEquiv.symm fb.1
    let ik : Fin p.rows × Fin 256 := finProdFinEquiv.symm rc.1
    KEStatementEncoding.encodeNat (p.w+1) (scalarValue p A ik.1 ik.2 rc.2) fb.2

theorem finalStage_eval (p : Shape) [Fact (1 < p.q)] (plan : Plan p)
    (x : Fin p.base → Bool) (a : State p)
    (hz : x plan.zero = false) (ho : x plan.one = true) (hfit : p.q ≤ 2^p.w)
    (ha : ∀ c, wordValue (a c) < p.q)
    (A : Matrix (Fin p.rows) (Fin (p.columns+1)) (Rq p.q 256))
    (hA : ∀ i j k, (wordValue (a (cell p i j k)) : ZMod p.q) = coeffEquiv (by decide) (A i j) k) :
    (finalStage p plan).eval (input p x a) = scalarBits p (signedAugmented p plan x A) := by
  funext out
  obtain ⟨⟨f,b⟩,rfl⟩ := finProdFinEquiv.surjective out
  obtain ⟨⟨r,j⟩,rfl⟩ := finProdFinEquiv.surjective f
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective r
  have hv := finalStage_value p plan x a hz ho hfit ha A hA i k j
  have he := KEStatementEncoding.encodeNat_decodeNat
    (fun b => (finalStage p plan).eval (input p x a) (finProdFinEquiv (field p i k j,b)))
  rw [KEStatementEncoding.decodeNat_eq_wordValue, hv] at he
  simpa only [scalarBits, Equiv.symm_apply_apply, field] using (congrFun he b).symm

theorem scalarWord_gates_le (p : Shape) [Fact (1 < p.q)] (plan : Plan p)
    (i : Fin p.rows) (k : Fin 256) (j : Fin (p.scalarColumns+1)) :
    (scalarWord p plan i k j).gates ≤ expansionGateBound p.w 256 := by
  refine Fin.lastCases ?_ (fun col => ?_) j
  · simp [scalarWord]
  · simp only [scalarWord, Fin.lastCases_castSucc, scalarEntryCircuit]
    exact linearResidueWord_gates_le _ _ _ _ _ _

theorem scalarStage_gates_le (p : Shape) [Fact (1 < p.q)] (plan : Plan p) :
    (scalarStage p plan).gates ≤ p.outputBits*expansionGateBound p.w 256 := by
  simp only [scalarStage, Circuit.gates_bundle, Circuit.gates_mapOutput]
  calc
    _ ≤ ∑ _ : Fin p.outputBits, expansionGateBound p.w 256 :=
      Finset.sum_le_sum (fun _ _ => scalarWord_gates_le p plan _ _ _)
    _ = _ := by simp

def finalGateBound (p : Shape) : Nat :=
  p.stateBits*signedForwardGateBound p.columns p.tagWidth p.w + p.outputBits*expansionGateBound p.w 256

theorem finalStage_gates_le (p : Shape) [Fact (1 < p.q)] (plan : Plan p) :
    (finalStage p plan).gates ≤ finalGateBound p := by
  rw [finalStage, Circuit.gates_comp]
  exact Nat.add_le_add (signStage_gates_le p plan) (scalarStage_gates_le p plan)

end NuSeal.CompilerCompAssembly
