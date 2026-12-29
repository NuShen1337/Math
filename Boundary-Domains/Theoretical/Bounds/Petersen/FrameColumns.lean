import Statement.Bounds.Sparse.WeightData

/-! # Coordinate witnesses in dimension equal to the total width -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Matrix Finset
open scoped Matrix

variable {k n r : ℕ}

theorem coordinate_frames (K : Type) [RCLike K] (f : Fin k → Fin r → Fin n)
    (hf : ∀ i, Function.Injective (f i)) :
    ∃ X : Fin k → Block K n r, (∀ i, (X i)ᴴ * X i = 1) ∧
      ∀ i j, (∀ a b, f i a ≠ f j b) → (X i)ᴴ * X j = 0 := by
  let X : Fin k → Block K n r :=
    fun i => Matrix.of fun u a => if f i a = u then 1 else 0
  have h (i j : Fin k) (a b : Fin r) :
      ((X i)ᴴ * X j) a b = if f i a = f j b then 1 else 0 := by
    rw [Matrix.mul_apply,sum_eq_single (f i a)]
    · simp [X,eq_comm]
    · intro u _ hu
      simp [X,Ne.symm hu]
    · simp
  refine ⟨X,fun i => ?_,fun i j he => ?_⟩
  · exact Matrix.ext fun a b => by simp only [h,Matrix.one_apply,(hf i).eq_iff]
  · exact Matrix.ext fun a b => by rw [h,ite_eq_right (he a b),Matrix.zero_apply]

theorem standard_frames (K : Type) [RCLike K] (k r : ℕ) :
    ∃ X : Fin k → Block K (k*r) r, (∀ i, (X i)ᴴ * X i = 1) ∧
      ∀ i j, i ≠ j → (X i)ᴴ * X j = 0 := by
  let f (i : Fin k) (u : Fin r) := finProdFinEquiv (i,u)
  obtain ⟨X,hX,ho⟩ := coordinate_frames K f
    (fun _ _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2)
  exact ⟨X,hX,fun i j hij => ho i j
    (fun _ _ h => hij (Prod.mk.inj (finProdFinEquiv.injective h)).1)⟩

end BoundaryDomains.Bounds.Petersen
