import Theoretical.Compiler.CompilerCompCircuitAssemblePrelude

set_option backward.isDefEq.respectTransparency false

/-! # Whole-array sorted signed columns, preserving the augmented target -/
noncomputable section
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler CompilerMixing RingEncoding
open scoped BigOperators

def signWord (p : Shape) (plan : Plan p) (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256) :
    Circuit p.inputs (p.w+1) :=
  Fin.lastCases (Circuit.select (slot p i (Fin.last p.columns) k))
    (fun col => signedForwardWord (raw p plan.seed) (raw p plan.one) p.w p.q
      (fun j b => raw p (plan.tags j b)) (fun j => raw p (plan.signs j)) col
      (fun j b => slot p i j.castSucc k b)) j

/-- The target is preserved while every matrix column is sorted and signed. -/
def signStage (p : Shape) (plan : Plan p) : Circuit p.inputs p.inputs :=
  (Circuit.select (raw p)).fanout (Circuit.bundle (fun out : Fin p.stateBits =>
    let cb : Fin p.cells × Fin (p.w+1) := finProdFinEquiv.symm out
    let rp : Fin p.rows × Fin p.payload := finProdFinEquiv.symm cb.1
    let jk : Fin (p.columns+1) × Fin 256 := finProdFinEquiv.symm rp.2
    (signWord p plan rp.1 jk.1 jk.2).mapOutput (fun _ : Fin 1 => cb.2)))

@[simp] theorem signStage_raw (p : Shape) (plan : Plan p) (y : Fin p.inputs → Bool) (j : Fin p.base) :
    (signStage p plan).eval y (raw p j) = y (raw p j) := by
  simp only [signStage, raw, Circuit.eval_fanout, Fin.append_left, Circuit.eval_select, Function.comp_def]

theorem signStage_word (p : Shape) (plan : Plan p) (y : Fin p.inputs → Bool)
    (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256) :
    (fun b => (signStage p plan).eval y (slot p i j k b)) = (signWord p plan i j k).eval y := by
  funext b
  simp only [signStage, slot, cell, Circuit.eval_fanout, Fin.append_right,
    Circuit.eval_bundle, Equiv.symm_apply_apply, Circuit.eval_mapOutput, Function.comp_def]

def permutation (p : Shape) (plan : Plan p) (x : Fin p.base → Bool) : Equiv.Perm (Fin p.columns) :=
  tagPermutation (fun j => wordValue (x ∘ plan.tags j))

/-- The last augmented column is the row-mixed target and is never signed. -/
def signedAugmented (p : Shape) (plan : Plan p) (x : Fin p.base → Bool)
    (A : Matrix (Fin p.rows) (Fin (p.columns+1)) (Rq p.q 256)) :
    Matrix (Fin p.rows) (Fin (p.columns+1)) (Rq p.q 256) :=
  fun i => Fin.lastCases (A i (Fin.last p.columns))
    (fun j => signAction (x (plan.signs j)) (A i ((permutation p plan x j).castSucc)))

theorem coefficient_sign {q d : Nat} [Fact (1 < q)] (hd : 0 < d) (b : Bool)
    (a : Rq q d) (k : Fin d) : coeffEquiv hd (signAction b a) k = signAction b (coeffEquiv hd a k) := by
  cases b <;> simp [signAction]

theorem signWord_cast (p : Shape) [Fact (1 < p.q)] (plan : Plan p)
    (x : Fin p.base → Bool) (a : State p)
    (ho : x plan.one = true) (hfit : p.q ≤ 2^p.w)
    (ha : ∀ c, wordValue (a c) < p.q)
    (A : Matrix (Fin p.rows) (Fin (p.columns+1)) (Rq p.q 256))
    (hA : ∀ i j k, (wordValue (a (cell p i j k)) : ZMod p.q) = coeffEquiv (by decide) (A i j) k)
    (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256) :
    (wordValue ((signWord p plan i j k).eval (input p x a)) : ZMod p.q) =
      coeffEquiv (by decide) (signedAugmented p plan x A i j) k := by
  have hq : 0 < p.q := lt_trans Nat.zero_lt_one (Fact.out : 1 < p.q)
  refine Fin.lastCases ?_ (fun col => ?_) j
  · simp only [signWord, Fin.lastCases_last, Circuit.eval_select, Function.comp_def, input_slot,
      signedAugmented]
    exact hA i _ k
  · simp only [signWord, Fin.lastCases_castSucc, signedAugmented]
    rw [coefficient_sign]
    have hh := signedForwardWord_cast (raw p plan.seed) (raw p plan.one) p.w p.q
      (fun j b => raw p (plan.tags j b)) (fun j => raw p (plan.signs j)) col
      (fun j b => slot p i j.castSucc k b) (input p x a)
      (by simpa only [input_raw] using ho) hq hfit
      (fun j => by simpa only [Function.comp_def, input_slot] using ha (cell p i j.castSucc k))
    simp only [Function.comp_def, input_raw, input_slot] at hh
    rw [hh]
    exact congrArg (signAction (x (plan.signs col))) (hA i _ k)

theorem signStage_cast (p : Shape) [Fact (1 < p.q)] (plan : Plan p)
    (x : Fin p.base → Bool) (a : State p)
    (ho : x plan.one = true) (hfit : p.q ≤ 2^p.w)
    (ha : ∀ c, wordValue (a c) < p.q)
    (A : Matrix (Fin p.rows) (Fin (p.columns+1)) (Rq p.q 256))
    (hA : ∀ i j k, (wordValue (a (cell p i j k)) : ZMod p.q) = coeffEquiv (by decide) (A i j) k)
    (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256) :
    (wordValue (fun b => (signStage p plan).eval (input p x a) (slot p i j k b)) : ZMod p.q) =
      coeffEquiv (by decide) (signedAugmented p plan x A i j) k := by
  rw [signStage_word]
  exact signWord_cast p plan x a ho hfit ha A hA i j k

theorem signWord_lt (p : Shape) (plan : Plan p) (x : Fin p.base → Bool) (a : State p)
    (ho : x plan.one = true) (hq : 0 < p.q) (hfit : p.q ≤ 2^p.w)
    (ha : ∀ c, wordValue (a c) < p.q) (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256) :
    wordValue ((signWord p plan i j k).eval (input p x a)) < p.q := by
  refine Fin.lastCases ?_ (fun col => ?_) j
  · simpa only [signWord, Fin.lastCases_last, Circuit.eval_select, Function.comp_def, input_slot] using
      ha (cell p i (Fin.last p.columns) k)
  · simp only [signWord, Fin.lastCases_castSucc]
    exact signedForwardWord_lt _ _ _ _ _ _ _ _ _
      (by simpa only [input_raw] using ho) hq hfit
      (fun j => by simpa only [Function.comp_def, input_slot] using ha (cell p i j.castSucc k))

theorem signStage_lt (p : Shape) (plan : Plan p) (x : Fin p.base → Bool) (a : State p)
    (ho : x plan.one = true) (hq : 0 < p.q) (hfit : p.q ≤ 2^p.w)
    (ha : ∀ c, wordValue (a c) < p.q) (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256) :
    wordValue (fun b => (signStage p plan).eval (input p x a) (slot p i j k b)) < p.q := by
  rw [signStage_word]
  exact signWord_lt p plan x a ho hq hfit ha i j k

theorem signWord_gates_le (p : Shape) (plan : Plan p)
    (i : Fin p.rows) (j : Fin (p.columns+1)) (k : Fin 256) :
    (signWord p plan i j k).gates ≤ signedForwardGateBound p.columns p.tagWidth p.w := by
  refine Fin.lastCases ?_ (fun col => ?_) j
  · simp [signWord]
  · simp only [signWord, Fin.lastCases_castSucc]
    exact signedForwardWord_gates_le _ _ _ _ _ _ _ _

theorem signStage_gates_le (p : Shape) (plan : Plan p) :
    (signStage p plan).gates ≤ p.stateBits*signedForwardGateBound p.columns p.tagWidth p.w := by
  simp only [signStage, Circuit.gates_fanout, Circuit.gates_select, Nat.zero_add,
    Circuit.gates_bundle, Circuit.gates_mapOutput]
  calc
    _ ≤ ∑ _ : Fin p.stateBits, signedForwardGateBound p.columns p.tagWidth p.w :=
      Finset.sum_le_sum (fun _ _ => signWord_gates_le p plan _ _ _)
    _ = _ := by simp

end NuSeal.CompilerCompAssembly
