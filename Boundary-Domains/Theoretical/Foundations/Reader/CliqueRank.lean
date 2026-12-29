import Statement.Foundations.Reader.CliqueData
import Theoretical.Foundations.Coefficients.FieldSupport
import Theoretical.Foundations.Tables.Compactness
import Theoretical.Foundations.Tables.Edge

/-! # An exact clique fills the space precisely at total rank d -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

variable {I : Type*} [Fintype I] {T : Table I d}

theorem Clique.left (h : Clique T) (i : I) : (∑ j, T j) * T i = T i := by
  rw [Matrix.sum_mul,Finset.sum_eq_single i]
  · exact (h.proj i).idem
  · exact fun j _ hj => h.orth _ _ hj
  · simp

theorem Clique.projection (h : Clique T) : IsProjection (∑ j, T j) := by
  constructor
  · simp only [conjTranspose_sum,(h.proj _).hermitian]
  · rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h.left i

theorem Clique.rank_total (h : Clique T) : (∑ j, T j).rank = totalRank T := by
  apply Nat.cast_injective (R := ℂ)
  rw [← h.projection.trace_eq_rank,trace_sum,totalRank,Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => (h.proj _).trace_eq_rank

theorem Clique.full_iff (h : Clique T) : totalRank T = d ↔ ∑ j, T j = 1 := by
  rw [← h.rank_total]
  constructor
  · intro ht
    have hr := (projection_one d).diff h.projection (Matrix.one_mul _)
    have he := hr.trace_eq_rank.symm
    rw [trace_sub,h.projection.trace_eq_rank,ht,trace_one,Fintype.card_fin,sub_self] at he
    have hz := Nat.cast_eq_zero.mp he
    rw [Matrix.rank,← Matrix.toLin'_apply',Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at hz
    exact (sub_eq_zero.mp (toLin'.injective (hz.trans (map_zero _).symm))).symm
  · intro he
    rw [he,rank_one,Fintype.card_fin]

omit [Fintype I] in
theorem from_edges {V : Type*} {E : V → V → Prop} {X : Table V d} {F : Coeff}
    (h : Fits F E 0 X) (f : I → V) (e : ∀ i j, i ≠ j → E (f i) (f j)) :
    Clique (X ∘ f) := by
  exact ⟨fun _ => h.proj _,fun i j hij => norm_le_zero_iff.mp (h.edge _ _ (e i j hij))⟩

end BoundaryDomains.Reader
