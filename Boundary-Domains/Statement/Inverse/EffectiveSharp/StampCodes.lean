import Statement.Inverse.GraphScore.SharpData
import Statement.Inverse.EffectiveSharp.OrderedIndex

/-! # Counting the distinct variable labels and numbering the charged cliques -/

namespace BoundaryDomains.Compiler.SharpCode

open Reader

variable {V J : Type} {n m : ℕ}
  (eV : V ≃ Fin n) (eJ : J ≃ Fin m) (L : J → Row V) (B : ℕ)

abbrev promptCode : Encodable Prompt :=
  Encodable.ofLeftInjection
    (fun p : Prompt => match p with
      | .r₁ => (0:ℕ)
      | .r₂ => 1
      | .r₃ => 2
      | .c₁ => 3
      | .c₂ => 4
      | .c₃ => 5)
    (fun j => match j with
      | 0 => some .r₁
      | 1 => some .r₂
      | 2 => some .r₃
      | 3 => some .c₁
      | 4 => some .c₂
      | _ => some .c₃)
    (by intro p; cases p <;> rfl)

def storedVars [DecidableEq V] (p : Row V) : Finset V :=
  Finset.univ.image p.var

abbrev variableList [DecidableEq V] (p : Row V) : Fintype ↥p.variables :=
  Fintype.ofFinset (storedVars p) (fun x => by
    change x ∈ storedVars p ↔ x ∈ p.variables
    simp [storedVars,Row.variables])

abbrev variableCode [DecidableEq V] [Encodable V] (p : Row V) : Encodable ↥p.variables :=
  letI : DecidablePred (fun x => x ∈ p.variables) := fun x =>
    decidable_of_iff (x ∈ storedVars p) (by simp [storedVars,Row.variables])
  Subtype.encodable

def stamps : ℕ :=
  letI := eV.decidableEq
  letI := Fintype.ofEquiv _ eJ.symm
  letI : ∀ j, Fintype ↥(L j).variables := fun j => variableList (L j)
  Fintype.card (Stamp L)

def stampIndex : Stamp L ≃ Fin (stamps eV eJ L) :=
  letI := eV.decidableEq
  letI := Fintype.ofEquiv _ eJ.symm
  letI := Encodable.ofEquiv _ eV
  letI := Encodable.ofEquiv _ eJ
  letI := promptCode
  letI : ∀ j, Fintype ↥(L j).variables := fun j => variableList (L j)
  letI : ∀ j, Encodable ↥(L j).variables := fun j => variableCode (L j)
  orderedIndex (Stamp L)

def slotIndex : Reader.Slot ≃ Fin 11 :=
  (orderedIndex Reader.Slot).trans (finCongr (by decide))

def budget : ℕ := B * stamps eV eJ L + m

def size : ℕ := B * (stamps eV eJ L * 11) + m * 11

def decode : Fin (size eV eJ L B) ≃ Sharp L B :=
  let light := (Equiv.prodCongr (stampIndex eV eJ L) slotIndex).trans finProdFinEquiv
  let left := (Equiv.prodCongr (Equiv.refl (Fin B)) light).trans finProdFinEquiv
  let right := (Equiv.prodCongr eJ (Equiv.refl Axis)).trans finProdFinEquiv
  ((Equiv.sumCongr left right).trans finSumFinEquiv).symm

end BoundaryDomains.Compiler.SharpCode
