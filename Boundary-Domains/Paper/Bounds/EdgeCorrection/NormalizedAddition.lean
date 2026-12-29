import Paper.Bounds.EdgeCorrection.TraceCut
import Paper.Bounds.EdgeCorrection.OrientationSum
import Paper.Bounds.Spectra.FrameInput

/-! # A single corrected Gram matrix satisfies both high-spectrum estimates -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem edgewise_reconstruction {P : Table V d} (hs : ∀ u v, E u v → E v u)
    (hL : ∀ u, ¬ E u u) (hw : 0 ≤ w) (hp : Fits .complex E w P) (hpos : 0 < score P) :
    ∃ g : Gram .complex E, g.size = totalRank P ∧ g.widths = (fun v => (P v).rank) ∧
      (∀ (Δ : ℕ) (t : ℝ), (∀ u, degree E u ≤ Δ) → 2*(Δ:ℝ)*w ≤ t → above g.psd t ≤ d) ∧
      ∀ t : ℝ, 0 < t → 1 - (d:ℝ)/g.size -
        2*(d:ℝ)*edgeNumber E*w/((g.size:ℝ)*t) ≤ fraction g t := by
  obtain ⟨e,A,ha,_,hr,hi,he,hn,_⟩ := frame_input hp hpos
  have hr' : A.rank ≤ d := by simpa only [copies,mul_one] using hr
  let g : Gram .complex E := ⟨_,hn,_,e,edgeNormalized E e A,
    corrected_positive e hs ha,
    fun _ _ => by simp [Coeff.admits],corrected_diagonal hL hi,
    fun _ _ hu => corrected_edges hL e A hu⟩
  refine ⟨g,Nat.mul_one _,funext (fun _ => Nat.mul_one _),?_,?_⟩
  · intro Δ t hd ht
    exact (high_degree e hs hd ha hw he ht).trans hr'
  · intro t ht
    exact almost_gram e hn hs hL ha hw he hr' ht

theorem edgewise_graph {P : Table V d} (G : SimpleGraph V)
    (hw : 0 ≤ w) (hp : Fits .complex G.Adj w P) (hpos : 0 < score P) :
    ∃ g : Gram .complex G.Adj, g.size = totalRank P ∧ g.widths = (fun v => (P v).rank) ∧
      (∀ (Δ : ℕ) (t : ℝ), (∀ u, degree G.Adj u ≤ Δ) → 2*(Δ:ℝ)*w ≤ t → above g.psd t ≤ d) ∧
      ∀ t : ℝ, 0 < t → 1 - (d:ℝ)/g.size -
        2*(d:ℝ)*G.edgeFinset.card*w/((g.size:ℝ)*t) ≤ fraction g t := by
  rw [← edge_number_eq]
  exact edgewise_reconstruction (fun _ _ h => h.symm) (fun u => G.loopless.irrefl u) hw hp hpos

end BoundaryDomains.Bounds.Spectral
