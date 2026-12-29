import Statement.Bounds.TriangularGrid.EntryDigits
import Theoretical.Foundations.FiniteTestRational.VerifiedInteger

/-! # Recovering all entries from the upper triangle -/

noncomputable section
namespace BoundaryDomains.Bounds.TriangleGrid

open Matrix FiniteTest Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} {d b p q D B : ℕ}


theorem recover {U : V → IntBlock d}
    (hs : ∀ v, IntegralSigns true b (U v)) (hb : Boxed b U) :
    ∃ c : Digits V d b, matrices c = U := by
  have hh (v : V) (i j : Fin d) : (U v i j).re = (U v j i).re :=
    (congrArg (fun M : IntBlock d => (M i j).re) (hs v).1).symm
  let f (v : V) (i j : Fin d) : Fin (2*b+1) :=
    ⟨((U v i j).re+(b:ℤ)).toNat,by
      have h := (abs_le.mp (hb v i j).1).2
      omega⟩
  have hf (v : V) (i j : Fin d) : f v i j = f v j i := by
    apply Fin.ext
    simp only [f,hh v i j]
  refine ⟨fun v => Sym2.lift ⟨f v,hf v⟩,?_⟩
  funext v
  apply Matrix.ext
  intro i j
  simp only [matrices,Matrix.of_apply,Sym2.lift_mk,f]
  have hr := (abs_le.mp (hb v i j).1).1
  have hi := (hs v).2.2 rfl i j
  ext <;> simp only <;> omega

end BoundaryDomains.Bounds.TriangleGrid
