import Theoretical.Foundations.Coefficients.Gram
import Theoretical.Foundations.Tables.Transport

/-! # Rank repair in the original physical dimension

A correction is a matrix B with ‖Pᵤ Pᵥ - B‖ ≤ z. Its rank is charged
to the target vertex v. Matrices on untested pairs can be set to zero.
-/

noncomputable section
namespace BoundaryDomains

open Matrix Module
open scoped Matrix Matrix.Norms.L2Operator
variable {d : ℕ} {V : Type*} {E : V → V → Prop} {z : ℝ}

section
variable {K : Type} [RCLike K]

theorem projection_onto (S : Submodule K (Fin d → K)) :
    ∃ P : Block K d d, IsProjection P ∧ P.mulVecLin.range = S := by
  let b := Module.finBasis K S
  let B : Matrix (Fin d) (Fin (finrank K S)) K := Matrix.of fun i j => (b j).val i
  have hb : LinearIndependent K B.col :=
    b.linearIndependent.map' S.subtype (Submodule.ker_subtype _)
  have hr : B.mulVecLin.range = S := by
    rw [range_mulVecLin]
    change Submodule.span K (Set.range (S.subtype ∘ b)) = S
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, S.range_subtype]
  have hu := gram_unit B hb
  refine ⟨_, columnProjection_proj B hu, le_antisymm ?_ ?_⟩
  · rw [columnProjection, Matrix.mul_assoc, mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans hr.le
  · refine hr.ge.trans ?_
    have he := congrArg Matrix.mulVecLin (columnProjection_fix B hu)
    rw [mulVecLin_mul] at he
    have hle := LinearMap.range_comp_le_range B.mulVecLin (columnProjection B).mulVecLin
    rw [he] at hle
    exact hle

end

theorem intersection_budget (S : Submodule ℂ (Fin d → ℂ)) (B : V → Square d)
    (s : Finset V) :
    finrank ℂ S ≤ finrank ℂ ↥(S ⊓ s.inf fun v => (B v).mulVecLin.ker) +
      ∑ v ∈ s, (B v).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, inf_top_eq, Finset.sum_empty, add_zero]
  | @insert v s hv ih =>
    let T := S ⊓ s.inf fun w => (B w).mulVecLin.ker
    let K := (B v).mulVecLin.ker
    have hq := (T ⊔ K).finrank_le
    have hi := Submodule.finrank_sup_add_finrank_inf_eq T K
    have hk := (B v).mulVecLin.finrank_range_add_finrank_ker
    rw [Finset.inf_insert, Finset.sum_insert hv, inf_comm (B v).mulVecLin.ker, ← inf_assoc]
    change finrank ℂ S ≤ finrank ℂ ↥(T ⊓ K) +
      (finrank ℂ (B v).mulVecLin.range + ∑ w ∈ s, (B w).rank)
    change finrank ℂ S ≤ finrank ℂ T + _ at ih
    change _ + finrank ℂ K = _ at hk
    omega

private theorem shrink_vertex (P : Square d) (hp : IsProjection P)
    [Fintype V] (B : V → Square d) :
    ∃ Q : Square d, IsProjection Q ∧ P * Q = Q ∧ (∀ u, B u * Q = 0) ∧
      P.rank ≤ Q.rank + ∑ u, (B u).rank := by
  let T := P.mulVecLin.range ⊓ Finset.univ.inf fun u => (B u).mulVecLin.ker
  obtain ⟨Q,hq,hr⟩ := projection_onto T
  have mem (x : Fin d → ℂ) : Q *ᵥ x ∈ T := by rw [← hr]; exact ⟨x,rfl⟩
  refine ⟨Q,hq,?_,?_,?_⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨x,hx⟩ := (mem (Pi.single i 1)).1
    rw [mulVecLin_apply] at hx
    rw [← hx, mulVec_mulVec, hp.idem]
  · intro u
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, zero_mulVec]
    exact (Finset.inf_le (f := fun v => (B v).mulVecLin.ker) (Finset.mem_univ u))
      (mem (Pi.single i 1)).2
  · unfold Matrix.rank
    rw [hr]
    exact intersection_budget _ _ _

/-- The supports can be shrunk simultaneously, at the given order and window. -/
theorem repair [Fintype V] (P : Table V d) (hp : ∀ v, IsProjection (P v))
    (B : V → V → Square d) (hb : ∀ u v, E u v → ‖P u * P v - B u v‖ ≤ z) :
    ∃ Q : Table V d, Fits .complex E z Q ∧ (∀ v, P v * Q v = Q v) ∧
      totalRank P ≤ totalRank Q + ∑ v, ∑ u, (B u v).rank := by
  choose Q hq hsub hker hr using fun v => shrink_vertex (P v) (hp v) (fun u => B u v)
  refine ⟨Q,⟨hq,fun _ _ _ => trivial,?_⟩,hsub,?_⟩
  · intro u v e
    have hL := congrArg Matrix.conjTranspose (hsub u)
    rw [conjTranspose_mul, (hq u).hermitian, (hp u).hermitian] at hL
    have he : Q u * ((P u * P v - B u v) * Q v) = Q u * Q v := by
      rw [sub_mul, hker v u, sub_zero, Matrix.mul_assoc, hsub v, ← Matrix.mul_assoc, hL]
    rw [← he]
    have shrink {A R : Square d} (h : IsProjection R) : ‖A * R‖ ≤ ‖A‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg A) h.norm_le_one)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (hq u).norm_le_one).trans ((shrink (hq v)).trans (hb u v e)))
  · unfold totalRank
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => hr v

/-- Exact variational identity with low-rank corrections. At zero tolerance
the residual on every tested pair must equal the edge product. -/
theorem penalty_max [Fintype V] (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    IsGreatest {s : ℝ | ∃ (P : Table V d) (B : V → V → Square d),
      (∀ v, IsProjection (P v)) ∧ (∀ u v, E u v → ‖P u * P v - B u v‖ ≤ z) ∧
      score P - (↑(∑ v, ∑ u, (B u v).rank) : ℝ) / d = s} (optimum .complex E d z) := by
  constructor
  · obtain ⟨P,hp,hopt⟩ := optimum_attained .complex E d hz
    exact ⟨P,fun _ _ => 0,hp.proj,fun u v e => by simpa using hp.edge u v e,
      by simp [hopt]⟩
  · rintro _ ⟨P,B,hp,hb,rfl⟩
    obtain ⟨Q,hq,_,hl⟩ := repair P hp B hb
    apply le_trans _ hq.le_optimum
    rw [score,score,sub_le_iff_le_add,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg _)

end BoundaryDomains
