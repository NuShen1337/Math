import Theoretical.Machines.Core.TraceGeneratorModel
import Theoretical.Machines.BitOracle.BitEmit
import Theoretical.Tiling.TilingInput

namespace NPOracle.BitEmit

open ThresholdEncoding ParityBatchOneQuery BitStream

theorem first_ones (i : Nat) (w : List Bool) :
    indexOnes.apply false (unary i ++ w) = List.replicate i true := by
  have done (v : List Bool) : indexOnes.scan false v = [] := by
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction i with
  | zero => exact done w
  | succ i ih => exact congrArg (List.cons true) ih

theorem map_range (k : Nat) : (List.finRange k).map Fin.val = List.range k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Fin.val_zero]
    congr 1
    change (List.finRange k).map (Nat.succ ∘ Fin.val) = _
    rw [← List.map_map, ih]

theorem indexed_fin (p : Polynomial Nat) {f : FunctionOnBits} (hf : Computes f)
    {q : List Bool → Nat} (count : ∀ w, q w = p.eval w.length)
    (children : ∀ w, Fin (q w) → List Bool)
    (eq : ∀ w i, f (unary i.val ++ w) = children w i) :
    Computes (fun w => (List.finRange (q w)).flatMap (children w)) := by
  have he : indexed p f = fun w => (List.finRange (q w)).flatMap (children w) := by
    funext w
    rw [indexed, ← count, ← map_range, List.flatMap_map]
    exact congrArg (fun g => (List.finRange (q w)).flatMap g) (funext (eq w))
  exact he ▸ loop p hf

private def binary (tag : Bool) (x y : List Bool) :=
  [true, false, tag] ++ unary 2 ++ (x ++ y)

private def agree (x y : List Bool) :=
  binary true (binary false x y) (binary false ([false,true,true] ++ x) ([false,true,true] ++ y))

private theorem binary_computes (tag : Bool) {f g : FunctionOnBits} (hf : Computes f) (hg : Computes g) :
    Computes (fun w => binary tag (f w) (g w)) :=
  append (constant _) (append hf hg)

private theorem agree_computes {f g : FunctionOnBits} (hf : Computes f) (hg : Computes g) :
    Computes (fun w => agree (f w) (g w)) :=
  binary_computes true (binary_computes false hf hg)
    (binary_computes false (append (constant _) hf) (append (constant _) hg))

private theorem both_code {n : Nat} (a b : UnboundedFormula (Fin n)) :
    encodeFormula (.both a b) = binary false (encodeFormula a) (encodeFormula b) := by
  unfold UnboundedFormula.both
  rw [encodeFormula, show List.finRange 2 = [0,1] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private theorem agree_code {n : Nat} (a b : UnboundedFormula (Fin n)) :
    encodeFormula (.agree a b) = agree (encodeFormula a) (encodeFormula b) := by
  unfold UnboundedFormula.agree UnboundedFormula.either
  rw [encodeFormula, show List.finRange 2 = [0,1] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change binary true (encodeFormula (.both a b)) (encodeFormula (.both (.neg a) (.neg b))) = _
  rw [both_code, both_code]
  rfl

theorem cast_code {n m : Nat} (h : n ≤ m) (a : UnboundedFormula (Fin n)) :
    encodeFormula (a.renameInputs (fun i => i.castLE h)) = encodeFormula a := by
  induction a with
  | literal | input => rfl
  | neg a ih => simp only [UnboundedFormula.renameInputs, encodeFormula, ih]
  | all a ih | any a ih => simp only [UnboundedFormula.renameInputs, encodeFormula, ih]

variable {n : List Bool → Nat} (C : ∀ w, BooleanCircuit (n w))

private theorem constraints (q : Polynomial Nat) (count : ∀ w, (C w).gateCount = q.eval w.length)
    (arity : Computes (fun w => unary (n w))) (gates : GateWriter C) :
    Computes (fun w => (List.finRange (C w).gateCount).flatMap (fun i =>
      agree (encodeFormula (.input (i.natAdd (n w)))) (encodeFormula ((C w).gate i)))) := by
  obtain ⟨G, hg⟩ := gates
  have port := append (constant [false,true,false]) (append (stream indexOnes false)
    (compose (stream untag false) arity))
  have test := agree_computes port (show Computes G.generate from ⟨G, rfl⟩)
  refine indexed_fin q test count _ ?_
  intro w i
  rw [first_ones, drop_index, hg]
  change agree ([false,true,false] ++ (List.replicate i.val true ++ unary (n w))) _ =
    agree ([false,true,false] ++ unary (n w + i.val)) _
  have he (x y : Nat) : unary (x + y) = List.replicate y true ++ unary x := by
    rw [Nat.add_comm, unary, unary, List.replicate_add, List.append_assoc]
  rw [he]

theorem trace_formula (q : Polynomial Nat) (count : ∀ w, (C w).gateCount = q.eval w.length)
    (arity : Computes (fun w => unary (n w))) (gates : GateWriter C)
    (out : Computes (fun w => unary (C w).output.val)) :
    Computes (fun w => encodeFormula (validTraceFormula (C w))) := by
  have port := append (constant [false,true,false]) out
  have rows := append (append (constant [true,false,false]) (unary_polynomial q))
    (constraints C q count arity gates)
  have h := binary_computes false port rows
  simp only [validTraceFormula, both_code]
  simp only [encodeFormula, agree_code, cast_code]
  simp only [← count] at h
  exact h

theorem trace_words (u q : Polynomial Nat) (width : ∀ w, n w = u.eval w.length)
    (count : ∀ w, (C w).gateCount = q.eval w.length) (gates : GateWriter C)
    (out : Computes (fun w => unary (C w).output.val)) :
    Computes (fun w => satCode (C w)) ∧ Computes (fun w => parityCode (C w)) := by
  have arity : Computes (fun w => unary (n w)) := by
    simp only [width]
    exact unary_polynomial _
  have size : Computes (fun w => unary (n w + (C w).gateCount)) := by
    simp only [width, count, ← Polynomial.eval_add]
    exact unary_polynomial _
  have body := trace_formula C q count arity gates out
  refine ⟨append size body, ?_⟩
  simp only [parityCode, BinaryResidue.encodeParityCircuit, GridTiling.formula_circuit_code]
  exact append size (append (append (constant _) size) body)

end NPOracle.BitEmit
