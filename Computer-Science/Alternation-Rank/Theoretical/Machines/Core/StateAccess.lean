import Theoretical.Machines.Circuits.FormulaWriter

namespace NPOracle.BitEmit

open BoundedTM2

variable {A K Λ σ : Type} {Γ : K → Type} {n cap base : A → Nat} {s : A → List Bool}
  [Enumeration K] [Enumeration σ] [Enumeration Λ] [∀ k, Enumeration (Γ k)]

def rowCode {n cap : Nat} (base : Nat) (f : ConfigurationFormula Γ Λ σ cap (Fin n)) :=
  (enumerateBits Γ Λ σ cap).map fun b => shiftCode base (indexedForm f b)

theorem StateWriter.access (hcap : Counts s cap) (pos : ∀ a, 0 < cap a)
    {f : (a : A) → ConfigurationFormula Γ Λ σ (cap a) (Fin (n a))}
    (h : StateWriter s base f) : Access s (fun a => rowCode (base a) (f a)) := by
  simp only [rowCode, enumerateBits, List.map_append, List.map_map, List.map_flatMap]
  apply Access.append
  · apply Access.append
    · exact Access.map _ _ h.label
    · exact Access.map _ _ h.register
  · apply Access.flatMap
    intro k
    apply Access.blocks hcap pos (Enumeration.entries (A := Option (Γ k))).length
    · intro a i
      rw [List.length_map]
    · intro j hj
      exact Access.map _ _ (h.cells k j hj)

end NPOracle.BitEmit
