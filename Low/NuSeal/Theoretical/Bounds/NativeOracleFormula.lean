import Complexitylib.Circuits.Encoding.Formula.Batch
import Theoretical.Circuits.ComplexityRawToNand
import Theoretical.Bounds.NativeClockedTime

/-! Typed finite Boolean formulas for the tape-frame adapter. The checked
raw-batch compiler emits actual NAND syntax, never a host-function gate. -/
noncomputable section
namespace NuSeal.OracleTapeFormula

open Complexity EncodedOracleDAG Exploration.ComplexityRawToNand

structure Formula (n : ℕ) where
  raw : BoolFormula
  valid : ∀ i ∈ raw.vars, i < n

namespace Formula
variable {n : ℕ}

def wire (i : Fin n) : Formula n := ⟨.var i.val, by
  intro j hj
  have h : j = i.val := by simpa [BoolFormula.vars] using hj
  rw [h]
  exact i.isLt⟩

def constant (b : Bool) : Formula n := by
  cases b
  · exact ⟨.fls, by simp [BoolFormula.vars]⟩
  · exact ⟨.tru, by simp [BoolFormula.vars]⟩

def invert (f : Formula n) : Formula n := ⟨.neg f.raw, f.valid⟩

def both (f g : Formula n) : Formula n := ⟨.conj f.raw g.raw, by
  intro i hi
  change i ∈ f.raw.vars ∪ g.raw.vars at hi
  rcases Finset.mem_union.mp hi with h | h
  · exact f.valid i h
  · exact g.valid i h⟩

def either (f g : Formula n) : Formula n := ⟨.disj f.raw g.raw, by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact f.valid i h
  · exact g.valid i h⟩

def select (b x y : Formula n) : Formula n := either (both b x) (both (invert b) y)

def someTrue : List (Formula n) → Formula n
  | [] => constant false
  | f::fs => either f (someTrue fs)

def eval (f : Formula n) (x : Bits n) : Bool :=
  f.raw.eval (fun i => if hi : i < n then x ⟨i,hi⟩ else false)

@[simp] theorem wire_eval (i : Fin n) (x : Bits n) : (wire i).eval x = x i := by
  simp [eval,wire,BoolFormula.eval]

@[simp] theorem constant_eval (b : Bool) (x : Bits n) : (constant b).eval x = b := by
  cases b <;> rfl

@[simp] theorem invert_eval (f : Formula n) (x : Bits n) : f.invert.eval x = !f.eval x := rfl

@[simp] theorem both_eval (f g : Formula n) (x : Bits n) :
    (f.both g).eval x = (f.eval x && g.eval x) := rfl

@[simp] theorem either_eval (f g : Formula n) (x : Bits n) :
    (f.either g).eval x = (f.eval x || g.eval x) := rfl

@[simp] theorem select_eval (b x y : Formula n) (v : Bits n) :
    (select b x y).eval v = if b.eval v then x.eval v else y.eval v := by
  unfold select
  simp only [either_eval,both_eval,invert_eval]
  cases b.eval v <;> simp

@[simp] theorem someTrue_eval (fs : List (Formula n)) (x : Bits n) :
    (someTrue fs).eval x = fs.any (fun f => f.eval x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [someTrue, ih]

@[simp] theorem wire_size (i : Fin n) : (wire i).raw.size = 1 := rfl

@[simp] theorem constant_size (b : Bool) : (constant (n := n) b).raw.size = 1 := by
  cases b <;> rfl

@[simp] theorem select_size (b x y : Formula n) :
    (select b x y).raw.size = 2*b.raw.size+x.raw.size+y.raw.size+4 := by
  unfold select either both invert
  dsimp [BoolFormula.size]
  omega

theorem someTrue_size (fs : List (Formula n)) (b : ℕ)
    (h : ∀ f ∈ fs, f.raw.size ≤ b) : (someTrue fs).raw.size ≤ (b+1)*fs.length+1 := by
  induction fs with
  | nil => simp [someTrue]
  | cons f fs ih =>
    have h₁ := h f (by simp)
    have h₂ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp only [someTrue,either,BoolFormula.size,List.length_cons,Nat.mul_succ]
    omega

private def batch {k : ℕ} (fs : Fin k → Formula n) : List BoolFormula :=
  List.ofFn fun i => (fs i).raw

private theorem batch_vars {k : ℕ} (fs : Fin k → Formula n) :
    ∀ f ∈ batch fs, ∀ j ∈ f.vars, j < n := by
  intro f hf j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  exact (fs i).valid j hj

private def batchWire {k : ℕ} (fs : Fin k → Formula n) (i : Fin k) :
    Fin (n+(BoolFormula.compileRawBatch n (batch fs)).length) :=
  ⟨BoolFormula.rawBatchOutputBase n (batch fs)+i.val, by
    have hi := i.isLt
    simp [BoolFormula.rawBatchOutputBase, batch]
    omega⟩

def circuit {k : ℕ} [NeZero n] (fs : Fin k → Formula n) : NandArithmetic.Circuit n k :=
  compileOutputs n (BoolFormula.compileRawBatch n (batch fs))
    (BoolFormula.topologicallyWellFormed_compileRawBatch n _ (batch_vars fs)) (batchWire fs)

theorem circuit_eval {k : ℕ} [NeZero n] (fs : Fin k → Formula n) (x : Bits n) :
    (circuit fs).eval x = fun j => (fs j).eval x := by
  let v : ℕ → Bool := fun i => if hi : i < n then x ⟨i,hi⟩ else false
  have hv : ∀ i < n, (Array.ofFn x)[i]? = some (v i) := by
    intro i hi
    simp [v,hi]
  obtain ⟨out,hout,_,_,packed⟩ :=
    BoolFormula.evalAux?_compileRawBatch n (batch fs) v (Array.ofFn x)
      (by simp) hv (batch_vars fs)
  funext j
  have hs := eval_compileOutputs n (BoolFormula.compileRawBatch n (batch fs))
    (BoolFormula.topologicallyWellFormed_compileRawBatch n _ (batch_vars fs)) (batchWire fs) x j
  rw [hout] at hs
  have h := packed (Fin.cast (by simp [batch]) j)
  have he : (batch fs).get (Fin.cast (by simp [batch]) j) = (fs j).raw := by
    unfold batch
    rw [List.get_ofFn]
    rfl
  rw [he] at h
  exact Option.some.inj (hs.symm.trans h)

theorem circuit_gates_le {k : ℕ} [NeZero n] (fs : Fin k → Formula n)
    (b : ℕ) (h : ∀ i, (fs i).raw.size ≤ b) :
    (circuit fs).gates ≤ 4*(k*(b+1)) := by
  have hc := gates_compileOutputs_le n (BoolFormula.compileRawBatch n (batch fs))
    (BoolFormula.topologicallyWellFormed_compileRawBatch n _ (batch_vars fs)) (batchWire fs)
  rw [BoolFormula.length_compileRawBatch] at hc
  have hs : ((batch fs).map BoolFormula.size).sum ≤ k*b := by
    have ht : ∀ u ∈ (batch fs).map BoolFormula.size, u ≤ b := by
      intro u hu
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      exact h i
    simpa [batch] using (List.sum_le_length_nsmul _ _ ht)
  have hl : (batch fs).length = k := by simp [batch]
  rw [hl] at hc
  have := Nat.mul_le_mul_left 4 (Nat.add_le_add_right hs k)
  rw [Nat.mul_succ] 
  exact hc.trans this

end Formula
end NuSeal.OracleTapeFormula
