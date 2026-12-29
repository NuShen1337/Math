import Statement.Foundations.HomInput.NamedRelations
import Theoretical.Bounds.Compression.Energy
import Theoretical.Foundations.Alternation.RowBound

/-! # Orthogonality is forced by the row sum -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

open Bounds

theorem row_orth [Fintype W] (P : W → Square d) (h : ∀ w, IsProjection (P w))
    (hs : ∑ w, P w = 1) {u v : W} (hne : u ≠ v) : P u * P v = 0 := by
  have he : (∑ w ∈ univ.erase u, pair (P u) (P w)) = 0 := by
    rw [sum_erase_eq_sub (mem_univ _),← pair_sum,hs,sub_eq_zero]
    rw [pair,pair,(h u).hermitian,Matrix.mul_one,(h u).idem]
  rw [← energy_zero,overlap (h u) (h v)]
  exact (sum_eq_zero_iff_of_nonneg (fun w _ => overlap_nonneg (h u) (h w))).mp
    he v (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)

theorem projection_rows (X Y : Graph) :
    assignment X.G.Adj Y.G.Adj ↔ Attained.maps Y X := by
  constructor
  · rintro ⟨d,hd,P,hp,hs,he⟩
    exact ⟨d,hd,fun z => P z.1 z.2,hp,fun _ _ _ _ => .intro,hs,
      fun x _ _ hn => row_orth (P x) (hp x) (hs x) hn,he⟩
  · rintro ⟨d,hd,P,hp⟩
    exact ⟨d,hd,fun x a => P (x,a),hp.proj,hp.complete,hp.edge⟩

end BoundaryDomains.HomInput
