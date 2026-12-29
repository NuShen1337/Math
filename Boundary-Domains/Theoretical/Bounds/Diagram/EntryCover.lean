import Theoretical.Bounds.Diagram.VertexLift
import Statement.Bounds.Panel.PanelDisplay
import Theoretical.Bounds.Panel.FirstFour

/-! # Verification of every directed edge of the assembled graph -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

variable {D : Diagram I R K} {P : Table (Option I) d} {T : Table K d}
  {W : Link I R K → Table Vertex d}

theorem installed_zero (hp : Clique P)
    (hw : ∀ l, Linked F (Sum.elim P T (first D l)) (P (lastAxis D l)) (W l))
    (hx : ∀ i j, D.exclude i j → P (some i) * T j = 0)
    (hy : ∀ r σ j, D.requirePort r σ j → W (.inl r) (out σ) * T j = 0)
    {x y : Node I R K} (h : directed D x y) : install P T W x * install P T W y = 0 := by
  rcases h with ⟨i,j,e,rfl,rfl⟩|⟨l,v,w,h,rfl,rfl⟩|⟨i,j,he,rfl,rfl⟩|⟨r,σ,j,he,rfl,rfl⟩
  · exact hp.orth _ _ e
  · have he := install_reader l (hw l)
    change (install P T W ∘ place D l) v * (install P T W ∘ place D l) w = 0
    rw [he]
    exact norm_le_zero_iff.mp ((hw l).fits.edge _ _ h)
  · exact hx i j he
  · exact hy r σ j he

theorem installed_proj (hp : Clique P) (ht : ∀ j, IsProjection (T j))
    (hw : ∀ l, Linked F (Sum.elim P T (first D l)) (P (lastAxis D l)) (W l))
    (x : Node I R K) : IsProjection (install P T W x) := by
  rcases x with (i|j)|⟨l,a⟩
  · exact hp.proj i
  · exact ht j
  · exact (hw l).fits.proj a.val

end BoundaryDomains.Bounds.Panels
