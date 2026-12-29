import Statement.Bounds.KernelPacking.PlacedData
import Theoretical.Foundations.Tables.Optimality

/-! # Two assigned columns in a fixed copy -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

variable {m : V → ℕ} {W : Bases m s} {T : Finset (Fin s)}

theorem place_inner (hw : ∀ i, (W i)ᴴ * W i = 1)
    (p q : Places b m) (i : V) (j : Fin b) :
    (∑ x, star (place W p i j x) * place W q i j x) =
      if p = q ∧ p.1 = i ∧ p.2.1 = j then 1 else 0 := by
  obtain ⟨u,l,y⟩ := p
  obtain ⟨v,h,z⟩ := q
  by_cases hu : u = i
  · subst u
    by_cases hv : v = i
    · subst v
      by_cases hl : l = j
      · subst l
        by_cases hh : h = j
        · subst h
          simpa [place,Matrix.mul_apply,Matrix.one_apply] using
            congrArg (fun M : Square (m i) => M y z) (hw i)
        · simp [place,hh,Ne.symm hh]
      · simp [place,hl]
    · simp [place,hv,Ne.symm hv]
  · simp [place,hu]

theorem assigned_inner [Fintype V] (hw : ∀ i, (W i)ᴴ * W i = 1)
    (p q : Places b m) :
    (∑ i, ∑ j, ∑ x, star (place W p i j x) * place W q i j x) =
      if p = q then 1 else 0 := by
  simp only [place_inner hw]
  by_cases he : p = q
  · simp [he,ite_and]
  · simp [he]

theorem placed_entries (hf : ∀ i, Entries F (W i)) (a : Allocation k b T m)
    (i : V) (j : Slot b k) : Entries F (placed W a i j) := by
  intro x y
  simp only [placed,of_apply,place]
  split_ifs <;> first | exact hf _ _ _ | exact F.zero

end BoundaryDomains.Bounds.Capacity
