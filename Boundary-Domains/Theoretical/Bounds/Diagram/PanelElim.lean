import Theoretical.Bounds.Diagram.PanelSimple
import Theoretical.Foundations.Reader.CliqueRank

/-! # A full configuration restricts to each of the installed readers -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

variable [Fintype I] {D : Diagram I R K} {T : Table (Node I R K) d}

theorem Full.vanish (h : Full D F T) {x y : Node I R K} (he : directed D x y) :
    T x * T y = 0 := by
  exact norm_le_zero_iff.mp (h.fits.edge _ _ (directed_adj D he))

theorem Full.axis_clique (h : Full D F T) : Clique (T ∘ rail) := by
  exact from_edges h.fits rail fun i j hn => directed_adj D (Or.inl ⟨i,j,hn,rfl,rfl⟩)

theorem Full.linked (h : Full D F T) (l : Link I R K) :
    Linked F (T (.inl (first D l))) (T (rail (lastAxis D l))) (T ∘ place D l) := by
  refine ⟨⟨fun _ => h.fits.proj _,fun _ => h.fits.coeff _,?_⟩,h.parts l,
    congrArg T (place_src D l),congrArg T (place_dst D l)⟩
  intro x y he
  exact h.fits.edge _ _ (directed_adj D (Or.inr (Or.inl ⟨l,x,y,he,rfl,rfl⟩)))

theorem Full.exclude (h : Full D F T) {i : I} {j : K} (he : D.exclude i j) :
    T (rail (some i)) * T (test j) = 0 := by
  exact h.vanish (Or.inr (Or.inr (Or.inl ⟨i,j,he,rfl,rfl⟩)))

theorem Full.link_port (h : Full D F T) {r : R} {σ : Bool} {j : K} (he : D.requirePort r σ j) :
    T (answer r σ) * T (test j) = 0 := by
  exact h.vanish (Or.inr (Or.inr (Or.inr ⟨r,σ,j,he,rfl,rfl⟩)))

end BoundaryDomains.Bounds.Panels
