import Complexitylib.Classes.PCP
import Theoretical.Circuits.ComplexityRawToNand

namespace NuSeal.Exploration.FPNand
open NuSeal.Compiler NuSeal.NandArithmetic Complexity

/-- Three NANDs synthesize both Boolean constants from an arbitrary last input. -/
def constantStage (n : Nat) : NandProgram (n + 1) ((((n + 1) + 1) + 1) + 1) :=
  let x : Fin (n + 1) := Fin.last n
  let p₁ := NandProgram.step (.inputs (n + 1)) x x
  let p₂ := NandProgram.step p₁ x.castSucc (Fin.last (n + 1))
  NandProgram.step p₂ (Fin.last ((n + 1) + 1)) (Fin.last ((n + 1) + 1))

@[simp] theorem constantStage_true {n : Nat} (input : Fin (n + 1) → Bool) :
    (constantStage n).eval input ((Fin.last ((n + 1) + 1)).castSucc) = true := by
  simp only [constantStage, NandProgram.eval, Fin.lastCases_castSucc, Fin.lastCases_last]
  cases input (Fin.last n) <;> rfl

@[simp] theorem constantStage_false {n : Nat} (input : Fin (n + 1) → Bool) :
    (constantStage n).eval input (Fin.last (((n + 1) + 1) + 1)) = false := by
  simp only [constantStage, NandProgram.eval, Fin.lastCases_castSucc, Fin.lastCases_last]
  cases input (Fin.last n) <;> rfl

/-- The prefix contains original data and then literal false and true. -/
def pins (n : Nat) : NuSeal.NandArithmetic.Circuit (n + 1) (n + 2) :=
  ⟨_, constantStage n, Fin.append
    (fun i : Fin n => (constantStage n).inputWire i.castSucc)
    (fun i : Fin 2 => if i = 0 then Fin.last (((n + 1) + 1) + 1)
      else (Fin.last ((n + 1) + 1)).castSucc)⟩

@[simp] theorem gates_pins (n : Nat) : (pins n).gates = 3 := rfl

@[simp] theorem eval_pins_data {n : Nat} (input : Fin (n + 1) → Bool) (i : Fin n) :
    (pins n).eval input (i.castAdd 2) = input i.castSucc := by
  simp [pins, NuSeal.NandArithmetic.Circuit.eval, NandProgram.eval_inputWire]

@[simp] theorem eval_pins_false {n : Nat} (input : Fin (n + 1) → Bool) :
    (pins n).eval input (Fin.natAdd n (0 : Fin 2)) = false := by
  simp [pins, NuSeal.NandArithmetic.Circuit.eval]

@[simp] theorem eval_pins_true {n : Nat} (input : Fin (n + 1) → Bool) :
    (pins n).eval input (Fin.natAdd n (1 : Fin 2)) = true := by
  simp [pins, NuSeal.NandArithmetic.Circuit.eval]

/-- A symbolic paired query, with unary index bits fixed to true. -/
def queryList {α : Type} (zero one : α) (j : Nat) : List α → List α
  | [] => zero :: one :: List.replicate j one
  | a :: xs => a :: a :: queryList zero one j xs

@[simp] theorem length_queryList {α : Type} (zero one : α) (j : Nat) (xs : List α) :
    (queryList zero one j xs).length = 2 * xs.length + 2 + j := by
  induction xs with
  | nil => simp [queryList]; omega
  | cons a xs ih => simp [queryList, ih]; omega

 theorem map_queryList {α : Type} (v : α → Bool) (zero one : α)
    (hz : v zero = false) (ho : v one = true) (j : Nat) (xs : List α) :
    (queryList zero one j xs).map v = pair (xs.map v) (List.replicate j true) := by
  induction xs with
  | nil => simp [queryList, pair, hz, ho]
  | cons a xs ih => simp [queryList, ih, pair_cons_eq]

def queryWires (n j : Nat) : List (Fin (n + 2)) :=
  queryList (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) j
    (List.ofFn (fun i : Fin n => i.castAdd 2))

@[simp] theorem length_queryWires (n j : Nat) :
    (queryWires n j).length = 2 * n + 2 + j := by simp [queryWires]

def queryWire (n j : Nat) (i : Fin (2 * n + 2 + j)) : Fin (n + 2) :=
  (queryWires n j).get ⟨i.val, by simp⟩

 theorem queryWire_list (n j : Nat) (input : Fin (n + 1) → Bool) :
    List.ofFn (fun i => (pins n).eval input (queryWire n j i)) =
      pair (List.ofFn (fun i : Fin n => input i.castSucc)) (List.replicate j true) := by
  have hmap := map_queryList ((pins n).eval input)
    (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2))
    (eval_pins_false input) (eval_pins_true input) j
    (List.ofFn (fun i : Fin n => i.castAdd 2))
  have hlist : List.ofFn (queryWire n j) = queryWires n j := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [queryWire]
  change List.ofFn (((pins n).eval input) ∘ queryWire n j) = _
  rw [← List.map_ofFn, hlist]
  simpa [queryWires, List.map_ofFn, Function.comp_def] using hmap

end NuSeal.Exploration.FPNand
