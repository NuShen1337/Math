import Statement.Inverse.EffectiveSharp.StampCodes
import Statement.Inverse.EffectiveSharp.WrittenSharp
import Statement.Inverse.EffectiveCubic.NumberedGraph

/-! # Computing the sharp graph from two finite alphabets and short rows -/

namespace BoundaryDomains.Compiler.SharpCode

variable {V J : Type} {n m : ℕ}
  (eV : V ≃ Fin n) (eJ : J ≃ Fin m) (L : J → Row V) (B : ℕ)

set_option synthInstance.maxSize 2048 in
def orderedBit : Fin (size eV eJ L B) → Fin (size eV eJ L B) → Bool :=
  letI := eV.decidableEq
  letI := eJ.decidableEq
  let vertex := decode eV eJ L B
  fun i j => directed L B (vertex i) (vertex j)

def output : CodeGraph.Diagram :=
  let test := orderedBit eV eJ L B
  { n := size eV eJ L B
    edge := fun i j => if i = j then false else test i j || test j i
    symm := by
      intro i j
      by_cases h : i = j
      · rw [h]
      · simp only [ite_eq_right h,ite_eq_right (Ne.symm h),Bool.or_comm]
    loopless := by intro i; simp }

end BoundaryDomains.Compiler.SharpCode
