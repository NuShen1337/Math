import Statement.Inverse.EffectiveSwitch.FixedRows

/-! # The computed multiplication and word tests are exactly the fixed unit program -/

namespace BoundaryDomains.CodeGraph

open RootTable Program Short

theorem literal_eq (i : Fin 3) (g : K) : literal i g = item 2 718 i g := by
  by_cases h : g = 1
  · simp [literal,item,h]
  · simp only [literal,item,dite_eq_right h]
    exact congrArg (fun l : Label => Atom.var (Sum.inl l))
      (Subtype.ext (sharedKey i g).property.symm)

theorem symbol_eq (s : Symbol Order) : symbol s = nameRoot 2 718 s := by
  simp only [symbol,nameRoot,literal_eq]

theorem suffix_eq (i : Fin 2) (k : ℕ) :
    suffixLetter i k = partialName 718 (mainWord Order) i k := by
  simp only [suffixLetter,partialName,symbol_eq]

theorem fixedRows_eq : fixedRows = unitProgram := by
  funext a
  rcases a with ⟨_,i,g,h⟩|⟨i,k⟩|k|⟨⟩ <;>
    simp only [fixedRows,unitProgram,mainTests,tests,prodTest,wordTest,
      literal_eq,symbol_eq,suffix_eq]

end BoundaryDomains.CodeGraph
