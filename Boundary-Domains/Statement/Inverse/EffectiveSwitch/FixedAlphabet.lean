import Statement.Foundations.GroupProgram.GroupLists
import Mathlib.Logic.Encodable.Pi

/-! # The fixed switch alphabets in root-table coordinates -/

namespace BoundaryDomains.CodeGraph

open RootTable

abbrev UnitLetter := Register 2 718

abbrev UnitIndex := Test unitCopies 2 718

abbrev tableEq : DecidableEq K := (coordinates Order).decidableEq

abbrev tableCode : Encodable K :=
  letI : Encodable (ZMod Order) := Encodable.ofEquiv _ (ZMod.finEquiv Order).toEquiv.symm
  Encodable.ofEquiv _ (coordinates Order)

/-- A shared label is precisely a pair whose element is outside the right root. -/
abbrev allowedLabel : DecidablePred (fun l : Fin 3 × K =>
    ∃ i g, g ≠ (1 : K) ∧ key i g = l) :=
  letI := tableEq
  fun l => decidable_of_iff (l.2 ≠ right Order (Multiplicative.ofAdd l.2.y)) (by
    constructor
    · intro hl
      refine ⟨l.1,l.2,?_,?_⟩
      · intro h
        apply hl
        rw [h]
        rfl
      · unfold key
        exact ite_eq_right hl
    · rintro ⟨i,g,hg,rfl⟩
      unfold key
      dsimp only
      split
      · rename_i h
        intro e
        have hy : g.y = 0 := congrArg LocalTable.x e
        apply hg
        rw [h,hy]
        rfl
      · assumption)

abbrev letterEq : DecidableEq UnitLetter :=
  letI := tableEq
  inferInstance

abbrev letterList : Fintype UnitLetter :=
  letI := allowedLabel
  inferInstance

abbrev letterCode : Encodable UnitLetter :=
  letI := tableCode
  letI := allowedLabel
  inferInstance

abbrev indexCode : Encodable UnitIndex :=
  letI := tableCode
  inferInstance

end BoundaryDomains.CodeGraph
