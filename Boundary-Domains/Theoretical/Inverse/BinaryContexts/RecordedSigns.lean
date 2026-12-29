import Theoretical.Inverse.BinaryContexts.SharedMargins

/-! # A global involution for each variable, including variables not asked -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}
variable {D : Questions C V} {T : Table D.Vertex d}

theorem margin_square (h : Fits F D.graph.Adj 0 T) {c : C}
    (hf : ∑ a, D.row T c a = 1) (i : Fin (D.width c)) :
    D.eventAt T c i false * D.eventAt T c i false = D.eventAt T c i false := by
  have hx := congrArg (D.eventAt T c i false * ·) (margin_total hf i)
  rwa [Matrix.mul_add,margin_cross h (i:=i) (j:=i) rfl (by decide : false ≠ true),
    add_zero,Matrix.mul_one] at hx

theorem observable_properties (h : Fits F D.graph.Adj 0 T) {c : C}
    (hf : ∑ a, D.row T c a = 1) (i : Fin (D.width c)) :
    Symmetry 1 (D.observable T c i) ∧ Entries F (D.observable T c i) := by
  refine ⟨⟨projection_one d,?_,Matrix.one_mul _,Matrix.mul_one _,?_⟩,?_⟩
  · rw [Questions.observable,conjTranspose_sub,margin_star h,margin_star h]
  · rw [observable_formula hf]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.one_mul,margin_square h hf]
    abel
  exact (margin_entries h i false).sub (margin_entries h i true)

theorem recorded_spectral {c : C} (hf : ∑ a, D.row T c a = 1)
    (i : Fin (D.width c)) (s : Bool) :
    spectral 1 (D.observable T c i) s = D.eventAt T c i s := by
  have he := margin_total hf i
  rw [spectral,Questions.observable,← he]
  cases s
  · have hh (P Q : Square d) : P+Q+Reader.flip false (P-Q) = (2:ℂ) • P := by
      rw [two_smul]; simp only [Reader.flip,Bool.false_eq_true,↓reduceIte]; abel
    rw [hh,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · have hh (P Q : Square d) : P+Q+Reader.flip true (P-Q) = (2:ℂ) • Q := by
      rw [two_smul]; simp only [Reader.flip,↓reduceIte]; abel
    rw [hh,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem choose_signs (h : Fits F D.graph.Adj 0 T) (hf : ∀ c, ∑ a, D.row T c a = 1) :
    ∃ X : Table V d, (∀ v, Symmetry 1 (X v)) ∧ (∀ v, Entries F (X v)) ∧
      ∀ c i, X (D.name c i) = D.observable T c i := by
  have hs (v : V) : ∃ A : Square d, Symmetry 1 A ∧ Entries F A ∧
      ∀ c i, D.name c i = v → A = D.observable T c i := by
    by_cases hv : ∃ c i, D.name c i = v
    · obtain ⟨c,i,rfl⟩ := hv
      obtain ⟨hu,he⟩ := observable_properties h (hf c) i
      exact ⟨_,hu,he,fun _ _ eq => same_sign h hf eq.symm⟩
    refine ⟨1,⟨projection_one d,conjTranspose_one,Matrix.one_mul _,Matrix.one_mul _,
      Matrix.one_mul _⟩,Entries.one _,fun c i he => ?_⟩
    exact (hv ⟨c,i,he⟩).elim
  choose X hu he hx using hs
  exact ⟨X,hu,he,fun c i => hx _ c i rfl⟩

end BoundaryDomains.Binary
