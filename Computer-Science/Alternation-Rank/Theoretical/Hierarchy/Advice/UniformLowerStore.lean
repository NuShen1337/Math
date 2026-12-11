import Theoretical.Machines.BitOracle.BitWriterState
import Theoretical.Hierarchy.Advice.BoundedFanInCompilerModel

namespace NPOracle.LocalArithmetization.UniformLower

open BoundedFanInCompiler BitEmit ThresholdEncoding SATQueryCertificate TodaExistential.Timed

variable {n k m : Nat}

def record (op left right out : Nat) : List Bool :=
  unary op ++ (unary left ++ (unary right ++ List.replicate out true))

def tag : Gate m → Nat
  | .literal b => if b then 1 else 0
  | .copy _ => 2
  | .neg _ => 3
  | .and _ _ => 4
  | .or _ _ => 5
  | .xor _ _ => 6

def first : Gate m → Nat
  | .literal _ => 0
  | .copy i | .neg i | .and i _ | .or i _ | .xor i _ => i.val

def second : Gate m → Nat
  | .literal _ | .copy _ | .neg _ => 0
  | .and _ j | .or _ j | .xor _ j => j.val

def encodeGate (out : Nat) (g : Gate m) := record (tag g) (first g) (second g) out

def rows (b : Builder n) := List.ofFn (fun i => encodeGate (n+i.val) (b.gate i))

def store (b : Builder n) := unary b.count ++ table (rows b)

def env (read : Fin k → Fin m) := table (List.ofFn fun i => List.replicate (read i).val true)

def result {b : Builder n} (e : Emission b) := unary e.result.val ++ store e.built

def packed {b : Builder n} (tail : List Bool) (e : Emission b) := frame tail (result e)

def prefixCode (p : Prefix n k) := frame (env p.wire) (store p.built)

theorem append_rows (b : Builder n) (g : Gate (n+b.count)) :
    rows (b.appendGate g) = rows b ++ [encodeGate (n+b.count) g] := by
  simp only [rows,Builder.appendGate,List.ofFn_succ',Fin.lastCases_castSucc,Fin.lastCases_last,
    Fin.val_castSucc,Fin.val_last,List.concat_eq_append]

theorem extend_env (read : Fin k → Fin m) (next : Fin m) :
    env (Fin.snoc read next) = env read ++ frame (List.replicate next.val true) [] := by
  unfold env
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc,Fin.snoc_last,table]

theorem env_cast {b : Builder n} (e : Emission b) (read : Fin k → Fin (n + b.count)) :
    env (fun i => e.readWire (read i)) = env read := rfl

theorem record_length {out : Nat} (g : Gate m) (h : out ≤ m) :
    (encodeGate out g).length ≤ 3*m + 9 := by
  cases g <;> simp only [encodeGate,record,tag,first,second,List.length_append,unary_length,
    List.length_replicate] <;> first | omega | split <;> omega

theorem table_length (xs : List (List Bool)) (bound : Nat) (le : ∀ x ∈ xs, x.length ≤ bound) :
    (table xs).length ≤ xs.length * (2*bound+1) := by
  induction xs with
  | nil => simp [table]
  | cons x xs ih =>
    have hx := le x List.mem_cons_self
    have ht := ih (fun y hy => le y (List.mem_cons_of_mem _ hy))
    rw [table_cons,frame,List.length_append,List.length_append,unary_length,List.length_cons,Nat.succ_mul]
    omega

theorem store_length (b : Builder n) :
    (store b).length ≤ b.count + 1 + b.count * (2*(3*(n+b.count)+9)+1) := by
  have le : ∀ x ∈ rows b, x.length ≤ 3*(n+b.count)+9 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (record_length (b.gate i) le_rfl).trans (by omega)
  have ht := table_length _ _ le
  rw [rows,List.length_ofFn] at ht
  rw [store,rows,List.length_append,unary_length]
  exact Nat.add_le_add_left ht _

theorem env_length (read : Fin k → Fin m) : (env read).length ≤ k*(2*m+1) := by
  have le : ∀ x ∈ List.ofFn (fun i => List.replicate (read i).val true), x.length ≤ m := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rw [List.length_replicate]
    exact (read i).isLt.le
  have ht := table_length _ _ le
  rw [List.length_ofFn] at ht
  exact ht

end NPOracle.LocalArithmetization.UniformLower
