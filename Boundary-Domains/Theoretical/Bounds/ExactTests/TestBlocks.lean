import Statement.Bounds.Geometry.TestData

/-! # Recovering every prescribed Gram block from its real equations -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {V : Type} {r : V → ℕ} {T : Finset (V × V)}

theorem block_split (e : (Σ v, Fin (r v)) ≃ Fin n) (Y : Block K m n) (v w : V) :
    block K e v w (Yᴴ*Y) = (splitColumns e Y v)ᴴ * splitColumns e Y w := by
  rfl

omit [RCLike K] in
theorem columns_split (e : (Σ v, Fin (r v)) ≃ Fin n) (X : Frames K d r) :
    splitColumns e (columns e X) = X := by
  funext v
  ext i j
  exact congrArg (fun t : Σ v, Fin (r v) => X t.1 i t.2) (e.symm_apply_apply ⟨v,j⟩)

theorem block_columns (e : (Σ v, Fin (r v)) ≃ Fin n) (X : Frames K d r) (v w : V) :
    block K e v w ((columns e X)ᴴ * columns e X) = (X v)ᴴ * X w := by
  rw [block_split,columns_split]

theorem recover_edges (e : (Σ v, Fin (r v)) ≃ Fin n) (X : Frames K d r) (Y : Block K m n)
    (h : edges K e T (Yᴴ*Y) = edges K e T ((columns e X)ᴴ * columns e X)) :
    ∀ a ∈ T, cross (splitColumns e Y) a = cross X a := by
  intro a ha
  have he := congrFun h ⟨a,ha⟩
  change block K e a.1 a.2 (Yᴴ*Y) = block K e a.1 a.2 ((columns e X)ᴴ * columns e X) at he
  rw [block_split,block_columns] at he
  exact he

theorem read_real {A B : Block ℝ d d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : realPart d A = realPart d B) : A = B := by
  ext i j
  have he := congrFun h (Sym2.mk i j)
  change A i j + A j i = B i j + B j i at he
  have h₁ : A j i = A i j := ha.apply i j
  have h₂ : B j i = B i j := hb.apply i j
  linarith

theorem read_complex {A B : Square d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : complexPart d A = complexPart d B) : A = B := by
  have he (i j) : (A i j).re + (A i j).im = (B i j).re + (B i j).im :=
    congrFun (congrFun h i) j
  ext i j
  have he' := he j i
  rw [← ha.apply j i,← hb.apply j i] at he'
  simp only [Complex.star_def,Complex.conj_re,Complex.conj_im] at he'
  apply Complex.ext <;> linarith [he i j]

end BoundaryDomains.Bounds.Reduction
