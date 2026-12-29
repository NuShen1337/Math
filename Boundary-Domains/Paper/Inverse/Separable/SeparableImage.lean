import Paper.Inverse.MatrixDiagrams.SourceEmbedding
import Paper.Inverse.Transfer.PolynomialMap

/-! # Restricting a rational solution to a star subalgebra -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

theorem subsolution [Fintype J] (B : StarSubalgebra ℂ R) (X : I → R)
    (hx : ∀ i, X i ∈ unitary R) (hb : ∀ i, X i ∈ B)
    (L : J → Expr I) (he : ∀ j, ringValue (algebraMap ℂ R) X (L j) = 0)
    (hm : MapsToRank B) : Nonempty (RankModel .complex L) := by
  let Y : I → B := fun i => ⟨X i,hb i⟩
  have hy (i : I) : Y i ∈ unitary B := by
    obtain ⟨h₁,h₂⟩ := Unitary.mem_iff.mp (hx i)
    exact Unitary.mem_iff.mpr ⟨Subtype.ext h₁,Subtype.ext h₂⟩
  apply transfer_by_map (algebraMap ℂ B) hm L Y hy
  intro j
  let φ : B →+* R := B.toSubalgebra.val.toRingHom
  have hφ : PreservesStar φ := fun _ => rfl
  have eq := polynomial_map (algebraMap ℂ B) (algebraMap ℂ R) φ hφ Y (L j)
  exact Subtype.ext (eq.trans (he j))

end BoundaryDomains.RankRing
