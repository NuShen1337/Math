import Theoretical.Bounds.Diagram.EntryCover
import Theoretical.Bounds.Panel.FrontPair

/-! # Fullness in the main partition and all auxiliary partitions -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

variable {D : Diagram I R K} {P : Table (Option I) d} {T : Table K d}
  {W : Link I R K → Table Vertex d}

theorem install_full [Fintype I] (hp : Clique P) (hh : ∑ i, P i = 1)
    (fp : ∀ i, Entries F (P i)) (ht : ∀ j, IsProjection (T j)) (ft : ∀ j, Entries F (T j))
    (hw : ∀ l, Linked F (Sum.elim P T (first D l)) (P (lastAxis D l)) (W l))
    (hx : ∀ i j, D.exclude i j → P (some i) * T j = 0)
    (hy : ∀ r σ j, D.requirePort r σ j → W (.inl r) (out σ) * T j = 0) :
    Full D F (install P T W) := by
  have ha := installed_proj hp ht hw
  refine ⟨⟨ha,?_,?_⟩,hp.full_iff.mpr hh,?_⟩
  · rintro ((i|j)|⟨l,a⟩)
    · exact fp i
    · exact ft j
    · exact (hw l).fits.coeff a.val
  · rintro x y ⟨_,he|he⟩
    · rw [installed_zero hp hw hx hy he,norm_zero]
    · rw [zero_rev (ha y) (ha x) (installed_zero hp hw hx hy he),norm_zero]
  · intro l p
    rw [← Function.comp_assoc,install_reader l (hw l)]
    exact (hw l).full p

end BoundaryDomains.Bounds.Panels
