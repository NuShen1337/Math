import Statement.Foundations.Attained.OrderedCopy

/-! # Transport of signed predecessor tests -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [LinearOrder V] [LinearOrder W]
  {R : Signs V} {S : Signs W} {g : Word V → Bool} {h : Word W → Bool} {e : V ≃o W}

theorem Aligned.reverse (u : Aligned e R S g h) : Aligned e.symm S R h g := by
  constructor
  · intro i j
    simpa using (u.positive (e.symm i) (e.symm j)).symm
  · intro i j
    simpa using (u.negative (e.symm i) (e.symm j)).symm
  · intro x
    rw [← u.eval]
    exact congrArg g (funext fun i => by simp)

theorem Aligned.history (u : Aligned e R S g h) (x y : Word W) (j : V) :
    History R (x ∘ e) (y ∘ e) j ↔ History S x y (e j) := by
  constructor
  · rintro ⟨hp,hn⟩
    constructor
    · intro k hk
      obtain ⟨i,rfl⟩ := e.surjective k
      exact hp i ((u.positive _ _).mpr hk)
    · intro k hk
      obtain ⟨i,rfl⟩ := e.surjective k
      exact hn i ((u.negative _ _).mpr hk)
  · exact fun h => ⟨fun i hi => h.1 _ ((u.positive _ _).mp hi),
      fun i hi => h.2 _ ((u.negative _ _).mp hi)⟩

theorem Aligned.compatible (u : Aligned e R S g h) (x y : Word W) :
    Compatible R (x ∘ e) (y ∘ e) ↔ Compatible S x y := by
  constructor
  · intro p k hk hc
    obtain ⟨j,rfl⟩ := e.surjective k
    exact p j hk ((u.history _ _ _).mpr hc)
  · exact fun p j hj hc => p _ hj ((u.history _ _ _).mp hc)

end BoundaryDomains.Attained
