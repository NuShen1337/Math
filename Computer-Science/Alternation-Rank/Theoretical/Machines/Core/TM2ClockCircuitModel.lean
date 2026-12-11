import Theoretical.Machines.Core.TM2FormulaSizeModel
import Theoretical.Witness.LayeredBooleanCircuitModel

namespace NPOracle.BoundedTM2

open Turing

variable {K Λ σ V : Type} {Γ : K → Type} {cap : Nat}

abbrev ConfigurationBit (Γ : K → Type) (Λ σ : Type) (cap : Nat) :=
  Option Λ ⊕ (σ ⊕ (Σ k : K, Fin cap × Option (Γ k)))

def indexedForm (f : ConfigurationFormula Γ Λ σ cap V) : ConfigurationBit Γ Λ σ cap → UnboundedFormula V
  | .inl l => f.label l
  | .inr (.inl r) => f.register r
  | .inr (.inr ⟨k, i, b⟩) => f.cells k i b

def indexedBit [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)]
    (s : Configuration Γ Λ σ cap) : ConfigurationBit Γ Λ σ cap → Bool
  | .inl l => decide (s.label = l)
  | .inr (.inl r) => decide (s.register = r)
  | .inr (.inr ⟨k, i, b⟩) => decide (s.cells k i = b)

def enumerateBits (Γ : K → Type) (Λ σ : Type) (cap : Nat)
    [Enumeration K] [Enumeration Λ] [Enumeration σ] [∀ k, Enumeration (Γ k)] : List (ConfigurationBit Γ Λ σ cap) :=
  (Enumeration.entries (A := Option Λ)).map Sum.inl ++ (Enumeration.entries (A := σ)).map (Sum.inr ∘ Sum.inl) ++
    (Enumeration.entries (A := K)).flatMap (fun k => (List.finRange cap).flatMap fun i =>
      (Enumeration.entries (A := Option (Γ k))).map fun b => Sum.inr (Sum.inr ⟨k, i, b⟩))

theorem enumerate_bits_complete [Enumeration K] [Enumeration Λ] [Enumeration σ] [∀ k, Enumeration (Γ k)]
    (bit : ConfigurationBit Γ Λ σ cap) : bit ∈ enumerateBits Γ Λ σ cap := by
  unfold enumerateBits
  rcases bit with label | rest
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨label, Enumeration.complete _, rfl⟩))
  rcases rest with reg | ⟨k, i, symbol⟩
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨reg, Enumeration.complete _, rfl⟩))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, Enumeration.complete _,
      List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨symbol, Enumeration.complete _, rfl⟩⟩⟩)

variable [DecidableEq K] [Enumeration K] [Enumeration σ] [DecidableEq σ] [Enumeration Λ] [DecidableEq Λ]
  [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)]

def bitAddress (bit : ConfigurationBit Γ Λ σ cap) : Fin (enumerateBits Γ Λ σ cap).length :=
  ⟨(enumerateBits Γ Λ σ cap).idxOf bit, List.idxOf_lt_length_of_mem (enumerate_bits_complete bit)⟩

def bitAt (slot : Fin (enumerateBits Γ Λ σ cap).length) : ConfigurationBit Γ Λ σ cap :=
  (enumerateBits Γ Λ σ cap)[slot.val]

@[simp] theorem bit_at_address (bit : ConfigurationBit Γ Λ σ cap) : bitAt (bitAddress bit) = bit :=
  List.getElem_idxOf _

def stateInputs (cap : Nat) :
    ConfigurationFormula Γ Λ σ cap (Fin (enumerateBits Γ Λ σ cap).length) :=
  ⟨fun l => .input (bitAddress (.inl l)), fun r => .input (bitAddress (.inr (.inl r))),
    fun k i a => .input (bitAddress (.inr (.inr ⟨k, i, a⟩)))⟩

def stepRules (code : Λ → TM2.Stmt Γ Λ σ) :
    Fin (enumerateBits Γ Λ σ cap).length → UnboundedFormula (Fin (enumerateBits Γ Λ σ cap).length) :=
  fun j => indexedForm (compileStep code (stateInputs cap)) (bitAt j)

def clockCircuit {n : Nat} (code : Λ → TM2.Stmt Γ Λ σ) (ticks : Nat) (initial : ConfigurationFormula Γ Λ σ cap (Fin n))
    (output : ConfigurationBit Γ Λ σ cap) : BooleanCircuit n :=
  LayeredBooleanCircuit.circuit ticks (fun j => indexedForm initial (bitAt j)) (stepRules code) (bitAddress output)

end NPOracle.BoundedTM2
