import Paper.Bounds.SchurTest.ScreenCorrect

/-! # Testing rational symmetric matrices and recovering a rational negative witness -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem pack_real (A : Matrix V V ℚ) :
    pack (A,0) = A.map (Rat.castHom ℂ) := by
  apply Matrix.ext
  intro i j
  simp [pack]

theorem real_hermitian {A : Matrix V V ℚ} (h : A.IsSymm) :
    (pack (A,0)).IsHermitian := by
  apply Matrix.ext
  intro i j
  have he : A j i = A i j := congrFun (congrFun h i) j
  simp [pack,he]

theorem rational_quad [Fintype V] (A : Matrix V V ℚ) (x : V → ℚ) :
    quad (pack (A,0)) (fun i => (x i:ℂ)) = ((x ⬝ᵥ A *ᵥ x:ℚ):ℝ) := by
  simp [quad,pack,dotProduct,Matrix.mulVec]

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ}

theorem check_iff (h : A.IsSymm) :
    check A = true ↔ (A.map (Rat.castHom ℂ)).PosSemidef := by
  rw [check,← pack_real]
  exact inspect_iff (real_hermitian h) (by simp)

theorem rational_rejection (h : A.IsSymm) (hf : check A = false) :
    ∃ x : Fin d → ℚ, x ⬝ᵥ A *ᵥ x < 0 := by
  obtain ⟨S,hs⟩ := Coeff.subfield .rational
  have he (i j) : pack (A,0) i j ∈ S :=
    (hs _).mpr ⟨A i j,by simp [pack]⟩
  obtain ⟨y,hy,hn⟩ := rejected (real_hermitian h) he (List.finRange d)
    (by change check A ≠ true; simp [hf])
  choose x hx using fun i => (show ∃ q : ℚ, y i = (q:ℂ) from (hs _).mp (hy i))
  rw [funext hx,rational_quad] at hn
  exact ⟨x,by exact_mod_cast hn⟩

end BoundaryDomains.Bounds.Schur
