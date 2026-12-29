import Theoretical.Bounds.Diagram.VertexPlace
import Theoretical.Inverse.GraphScore.SimpleReader

/-! # No loops and no incidental edges between test vertices -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

variable (D : Diagram I R K)

theorem directed_ne {x y : Node I R K} (h : directed D x y) : x ≠ y := by
  rcases h with ⟨i,j,e,rfl,rfl⟩|⟨l,v,w,h,rfl,rfl⟩|⟨i,j,_,rfl,rfl⟩|⟨r,σ,j,_,rfl,rfl⟩
  · simp [rail,e]
  · exact fun h' => Compiler.reader_no_loop v (by rwa [← place_injective D l h'] at h)
  · simp [rail,test]
  · simp [answer,test]

theorem directed_adj {x y : Node I R K} (h : directed D x y) : (net D).Adj x y := by
  exact ⟨directed_ne D h,Or.inl h⟩

theorem tests_apart (i j : K) : ¬ directed D (test i) (test j) := by
  rintro (⟨a,b,_,h,_⟩|⟨l,v,w,h,hv,hw⟩|⟨a,b,_,h,_⟩|⟨r,σ,b,_,h,_⟩)
  · simp [test,rail] at h
  · rw [place_test D l hv.symm,place_test D l hw.symm] at h
    exact Compiler.reader_no_loop _ h
  · simp [test,rail] at h
  · simp [test,answer] at h

end BoundaryDomains.Bounds.Panels
