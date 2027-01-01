import Statement.ProjectiveRank
import Theoretical.Foundations.Tables.DirectSum
import Theoretical.Foundations.Tables.Endpoints
import Paper.Inverse.Continuity.SharpEndpoints
import Paper.Inverse.Shared.SharedCost
import Paper.Inverse.Realization.TraceRounding
import Theoretical.Inverse.ExactClock.ScalarPhase
import Theoretical.Inverse.Shared.SharedUpper
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Polynomial.RationalRoot
import Theoretical.Foundations.RankObstruction.Integral
import Theoretical.Inverse.Shared.SharedLower
import Theoretical.Foundations.Clipping.UnionWindows
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Packing to Rank. Auxiliary results and the Boundary Domains interface -/

noncomputable section
namespace PackingToRank

/-!
## Zero tolerance, matrices and subspaces

At zero tolerance a BD table consists of complex orthogonal projections whose
products vanish on edges. Passing to ranges and back preserves each rank.
-/

section Packing

open BoundaryDomains Matrix Module
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {V : Type*} {G : SimpleGraph V} {d r : ℕ}

/-- A rank-`r` projection on a nonempty graph requires at least `r` dimensions. -/
theorem HasRepresentation.rank_le [Nonempty V] {G : SimpleGraph V} {D r : ℕ}
    (h : HasRepresentation G D r) : r ≤ D := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨P, hP, _⟩ := h
  rw [← (hP v).2.2]
  simpa using (P v).rank_le_card_width

theorem ratios_bddBelow (G : SimpleGraph V) : BddBelow (ratios G) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨D, r, _, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem HasRepresentation.rank_bound {G : SimpleGraph V} {D r : ℕ}
    (h : HasRepresentation G D r) (hr : 0 < r) :
    xiF G ≤ (D : ℝ) / r :=
  csInf_le (ratios_bddBelow G) ⟨D, r, hr, h, rfl⟩

@[simp] theorem dim_space (d : ℕ) : finrank ℂ (Space d) = d := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

theorem dim_imageSpace (A : Square d) : finrank ℂ (imageSpace A) = A.rank := by
  rw [imageSpace, toEuclideanLin_eq_toLin_orthonormal]
  exact (Matrix.rank_eq_finrank_range_toLin A _ _).symm

private theorem lin_mul (A B : Square d) :
    toEuclideanLin (A * B) = toEuclideanLin A ∘ₗ toEuclideanLin B :=
  toLpLin_mul_same 2 A B

theorem imageSpace_packing {P : Table V d} (h : Fits .complex G.Adj 0 P) :
    IsPacking G (fun v => imageSpace (P v)) := by
  intro u v huv
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have ha : (toEuclideanLin (P u)).adjoint = toEuclideanLin (P u) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, (h.proj u).hermitian]
  rw [← LinearMap.adjoint_inner_right, ha, ← LinearMap.comp_apply, ← lin_mul,
    h.strictEdge huv, map_zero, LinearMap.zero_apply, inner_zero_right]

theorem lin_projection (U : Submodule ℂ (Space d)) :
    toEuclideanLin (projection U) = U.starProjection.toLinearMap :=
  toEuclideanLin.apply_symm_apply _

theorem rank_projection (U : Submodule ℂ (Space d)) :
    (projection U).rank = finrank ℂ U := by
  rw [← dim_imageSpace, imageSpace, lin_projection, Submodule.range_starProjection]

theorem projection_fits {U : V → Submodule ℂ (Space d)} (h : IsPacking G U) :
    Fits .complex G.Adj 0 (fun v => projection (U v)) := by
  refine ⟨fun v => ⟨?_, ?_⟩, fun _ _ _ => trivial, ?_⟩
  · apply toEuclideanLin.injective
    rw [toEuclideanLin_conjTranspose_eq_adjoint, lin_projection]
    exact (U v).starProjection_isSymmetric.adjoint_eq
  · apply toEuclideanLin.injective
    rw [lin_mul, lin_projection]
    apply LinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr ((U v).starProjection_apply_mem x)
  · intro u v huv
    apply norm_le_zero_iff.mpr
    apply toEuclideanLin.injective
    rw [lin_mul, lin_projection, lin_projection, map_zero]
    apply LinearMap.ext
    intro x
    exact (U u).starProjection_apply_eq_zero_iff.mpr
      ((h huv).ge ((U v).starProjection_apply_mem x))

theorem hasRepresentation_iff_fits :
    HasRepresentation G d r ↔ ∃ P : Table V d,
      Fits .complex G.Adj 0 P ∧ ∀ v, (P v).rank = r := by
  constructor
  · rintro ⟨P, hp, he⟩
    exact ⟨P, ⟨fun v => ⟨(hp v).1, (hp v).2.1⟩, fun _ _ _ => trivial,
      fun u v h => norm_le_zero_iff.mpr (he u v h)⟩, fun v => (hp v).2.2⟩
  · rintro ⟨P, hp, hr⟩
    exact ⟨P, fun v => ⟨(hp.proj v).hermitian, (hp.proj v).idem, hr v⟩,
      fun _ _ h => hp.strictEdge h⟩

theorem hasRepresentation_iff_subspaces :
    HasRepresentation G d r ↔ ∃ U : V → Submodule ℂ (Space d),
      IsPacking G U ∧ ∀ v, finrank ℂ (U v) = r := by
  rw [hasRepresentation_iff_fits]
  constructor
  · rintro ⟨P, hp, hr⟩
    exact ⟨_, imageSpace_packing hp, fun v => (dim_imageSpace _).trans (hr v)⟩
  · rintro ⟨U, hu, hr⟩
    exact ⟨_, projection_fits hu, fun v => (rank_projection _).trans (hr v)⟩

variable [Fintype V]

theorem le_packingRank_iff :
    r ≤ packingRank G d ↔ ∃ U : V → Submodule ℂ (Space d),
      IsPacking G U ∧ r ≤ ∑ v, finrank ℂ (U v) := by
  constructor
  · intro hr
    obtain ⟨P, hp, hmax⟩ := peakRank_attained .complex G.Adj d (le_refl 0)
    refine ⟨_, imageSpace_packing hp, ?_⟩
    simpa only [dim_imageSpace, totalRank] using (hr.trans_eq hmax.symm)
  · rintro ⟨U, hu, hr⟩
    exact hr.trans (by simpa only [totalRank, rank_projection] using (projection_fits hu).le_peakRank)

end Packing

/-!
## Orthogonal blocks

Dimension bookkeeping in a finite-dimensional complex inner product space.
We use finite suprema for the induction on the number of private blocks.
-/

section Geometry

open Module Submodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {V : Type*} {r m : ℕ}

theorem dim_sup_ortho {U W : Submodule ℂ E} (h : U ⟂ W) :
    finrank ℂ (U ⊔ W : Submodule ℂ E) = finrank ℂ U + finrank ℂ W := by
  have hd := finrank_sup_add_finrank_inf_eq U W
  rw [h.disjoint.eq_bot, finrank_bot, add_zero] at hd
  exact hd

/-- An arbitrary number of dimensions can be retained, including zero. -/
theorem exists_piece (U : Submodule ℂ E) (h : r ≤ finrank ℂ U) :
    ∃ W : Submodule ℂ E, W ≤ U ∧ finrank ℂ W = r := by
  have h' : finrank ℂ (Space r) ≤ finrank ℂ U := (dim_space r).trans_le h
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h'
  refine ⟨(LinearMap.range f).map U.subtype, map_subtype_le _ _, ?_⟩
  rw [finrank_map_subtype_eq, LinearMap.finrank_range_of_inj hf, dim_space]

private theorem dim_finset_sup (B : V → Submodule ℂ E) (s : Finset V)
    (h : (s : Set V).Pairwise fun i j => B i ⟂ B j) :
    finrank ℂ ↥(s.sup B) = ∑ i ∈ s, finrank ℂ (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' : s.sup B ⟂ B i := by
      apply Finset.sup_le
      intro j hj
      exact (h (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _)
        (by rintro rfl; contradiction)).le
    have hs : (s : Set V).Pairwise fun i j => B i ⟂ B j :=
      h.mono (show (s : Set V) ⊆ (↑(insert i s : Finset V) : Set V) from
        fun _ hj => Finset.mem_insert_of_mem hj)
    rw [Finset.sup_insert, Finset.sum_insert hi, dim_sup_ortho hi'.symm, ih hs]

theorem dim_iSup_ortho [Fintype V] {B : V → Submodule ℂ E}
    (h : Pairwise fun i j => B i ⟂ B j) :
    finrank ℂ ↥(⨆ i, B i) = ∑ i, finrank ℂ (B i) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact dim_finset_sup _ _ fun _ _ _ _ hij => h hij

theorem dim_blocks [Fintype V] {B : V → Submodule ℂ E}
    (h : Pairwise fun i j => B i ⟂ B j) (hr : ∀ i, finrank ℂ (B i) = r) :
    finrank ℂ ↥(⨆ i, B i) = Fintype.card V * r := by
  rw [dim_iSup_ortho h]
  simp [hr]

private theorem blocks_on (s : Finset V) (h : s.card * r ≤ finrank ℂ E) :
    ∃ B : V → Submodule ℂ E, (∀ i ∈ s, finrank ℂ (B i) = r) ∧
      (s : Set V).Pairwise fun i j => B i ⟂ B j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⊥, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul] at h
    obtain ⟨B, hB, hp⟩ := ih (by omega)
    have hd : finrank ℂ ↥(s.sup B) = s.card * r := by
      rw [dim_finset_sup B s hp, Finset.sum_congr rfl hB, Finset.sum_const, smul_eq_mul]
    obtain ⟨K, hK, hk⟩ := exists_piece (s.sup B)ᗮ (r := r)
      (by have := (s.sup B).finrank_add_finrank_orthogonal; omega)
    have hKB (j) (hj : j ∈ s) : K ⟂ B j :=
      (isOrtho_iff_le.mpr hK).mono_right (Finset.le_sup hj)
    have ne (j) (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
    refine ⟨Function.update B i K, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_self, hk]
      rw [Function.update_of_ne (ne j hj), hB j hj]
    · intro j hj k hk' hjk
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · have hks := (Finset.mem_insert.mp hk').resolve_left hjk.symm
        rw [Function.update_self, Function.update_of_ne hjk.symm]
        exact hKB _ hks
      rw [Function.update_of_ne (ne j hjs)]
      rcases Finset.mem_insert.mp hk' with rfl | hks
      · rw [Function.update_self]
        exact (hKB _ hjs).symm
      rw [Function.update_of_ne (ne k hks)]
      exact hp hjs hks hjk

/-- Construct private `r`-dimensional orthogonal blocks without choosing a vertex order. -/
theorem exists_blocks [Fintype V] (h : Fintype.card V * r ≤ finrank ℂ E) :
    ∃ B : V → Submodule ℂ E, (∀ i, finrank ℂ (B i) = r) ∧
      Pairwise fun i j => B i ⟂ B j := by
  obtain ⟨B, hB, hp⟩ := blocks_on (Finset.univ : Finset V) h
  exact ⟨B, fun i => hB i (Finset.mem_univ _),
    fun _ _ hij => hp (Finset.mem_univ _) (Finset.mem_univ _) hij⟩

/-- Equal dimensions identify the given space with the standard complex space. -/
def coordinates (h : finrank ℂ E = m) : E ≃ₗᵢ[ℂ] Space m :=
  ((stdOrthonormalBasis ℂ E).reindex (finCongr h)).repr

end Geometry

/-! ## Coordinate changes and the four edge conditions of F(G) -/

section Spaces

open Module Submodule
open scoped InnerProductSpace

variable {V : Type*} {G : SimpleGraph V} {D r m : ℕ}

theorem transfer_card (V : Type*) [Fintype V] :
    Fintype.card (Vertex V) = 2 * Fintype.card V + 1 := by
  simp [Vertex, two_mul]

/-- The edges require precisely a clique, a packing, the off-diagonal
cross-orthogonalities and a common perpendicular to the second copy. -/
theorem transfer_iff_spaces :
    HasRepresentation (transfer G) D r ↔
    ∃ (B X : V → Submodule ℂ (Space D)) (C : Submodule ℂ (Space D)),
      (∀ i, finrank ℂ (B i) = r) ∧ (∀ i, finrank ℂ (X i) = r) ∧ finrank ℂ C = r ∧
      (Pairwise fun i j => B i ⟂ B j) ∧ IsPacking G X ∧
      (∀ ⦃i j⦄, i ≠ j → X i ⟂ B j) ∧ ∀ i, X i ⟂ C := by
  rw [hasRepresentation_iff_subspaces]
  constructor
  · rintro ⟨U, hu, hd⟩
    refine ⟨fun i => U (some (.inl i)), fun i => U (some (.inr i)), U none,
      fun _ => hd _, fun _ => hd _, hd _, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ hij => hu hij
    · exact fun _ _ hij => hu hij
    · exact fun _ _ hij => hu hij
    · exact fun _ => hu trivial
  · rintro ⟨B, X, C, hb, hx, hc, hbb, hxx, hxb, hxc⟩
    refine ⟨fun a => a.elim C (Sum.elim B X), ?_, ?_⟩
    · rintro (_ | (i | i)) (_ | (j | j)) h
      · exact False.elim h
      · exact False.elim h
      · exact (hxc j).symm
      · exact False.elim h
      · exact hbb h
      · exact (hxb (Ne.symm h)).symm
      · exact hxc i
      · exact hxb h
      · exact hxx h
    · rintro (_ | (i | i))
      · exact hc
      · exact hb i
      · exact hx i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype V]

/-- A packing in a specified `m`-dimensional summand has precisely the same
rank budget as a packing in ℂ^m. This includes the zero-dimensional case. -/
theorem le_packingRank_iff_inside (R : Submodule ℂ E) (hd : finrank ℂ R = m) :
    r ≤ packingRank G m ↔ ∃ U : V → Submodule ℂ E, (∀ i, U i ≤ R) ∧
      IsPacking G U ∧ r ≤ ∑ i, finrank ℂ (U i) := by
  let e := coordinates hd
  rw [le_packingRank_iff]
  constructor
  · rintro ⟨U, hu, hr⟩
    let W := fun i => (U i).map e.symm.toLinearEquiv.toLinearMap
    refine ⟨fun i => (W i).map R.subtype, fun _ => map_subtype_le _ _, ?_, ?_⟩
    · exact fun _ _ hij => ((hu hij).map e.symm.toLinearIsometry).map R.subtypeₗᵢ
    · refine hr.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [finrank_map_subtype_eq]
      exact (e.symm.toLinearEquiv.finrank_map_eq (U i)).symm
  · rintro ⟨U, hR, hu, hr⟩
    let W := fun i => (U i).comap R.subtype
    refine ⟨fun i => (W i).map e.toLinearEquiv.toLinearMap, ?_, ?_⟩
    · exact fun _ _ hij => ((hu hij).comap R.subtypeₗᵢ).map e.toLinearIsometry
    · refine hr.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      exact (comapSubtypeEquivOfLe (hR i)).finrank_eq.symm.trans
        (e.toLinearEquiv.finrank_map_eq (W i)).symm

/-- Giving every vertex its own orthogonal block supplies a representation
at every common rank. -/
theorem trivial_representation (G : SimpleGraph V) (r : ℕ) :
    HasRepresentation G (Fintype.card V * r) r := by
  obtain ⟨B, hb, hp⟩ := exists_blocks (V := V) (r := r)
    (dim_space (Fintype.card V * r)).ge
  exact hasRepresentation_iff_subspaces.mpr ⟨B, fun _ _ hij => hp hij.ne, hb⟩

end Spaces

/-! ## From a packing to a common-rank representation -/

section Construct

open Module Submodule
open scoped InnerProductSpace

variable {V : Type*} {G : SimpleGraph V} {r m : ℕ}

/-- Spend exactly `r` units from the available rank at the vertices. -/
private theorem distribute (f : V → ℕ) (s : Finset V) (hr : r ≤ ∑ i ∈ s, f i) :
    ∃ t : V → ℕ, (∀ i, t i ≤ f i) ∧ ∑ i ∈ s, t i = r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at hr
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [hr]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hr
    obtain ⟨t, ht, he⟩ := ih (r := r - f i) (by omega)
    refine ⟨Function.update t i (min r (f i)), ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · rw [hj, Function.update_self]
        exact min_le_right _ _
      rw [Function.update_of_ne hj]
      exact ht j
    · have hs : ∑ j ∈ s, Function.update t i (min r (f i)) j = ∑ j ∈ s, t j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Function.update_of_ne (by rintro rfl; contradiction) _ _
      rw [Finset.sum_insert hi, Function.update_self, hs, he]
      omega

variable [Fintype V]

/-- The forward implication also works when `r = 0`. The unused part of
each private block contributes to the single extra vertex. -/
theorem representation_of_packing (hr : r ≤ packingRank G m) :
    HasRepresentation (transfer G) (Fintype.card V * r + m) r := by
  let D := Fintype.card V * r + m
  obtain ⟨B, hb, hbb⟩ := exists_blocks (V := V) (r := r) (E := Space D)
    ((Nat.le_add_right _ _).trans_eq (dim_space D).symm)
  let R := (⨆ i, B i)ᗮ
  have hd : finrank ℂ R = m := by
    have h := (⨆ i, B i).finrank_add_finrank_orthogonal
    rw [dim_blocks hbb hb, dim_space] at h
    exact Nat.add_left_cancel h
  have hRB (i) : R ⟂ B i :=
    (isOrtho_orthogonal_left _).mono_right (le_iSup B i)
  obtain ⟨U, hu, hUU, hsum⟩ := (le_packingRank_iff_inside R hd).mp hr
  obtain ⟨t, ht, htotal⟩ := distribute (fun i => finrank ℂ (U i)) Finset.univ hsum
  have htr (i) : t i ≤ r :=
    (Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq htotal
  choose W hw dw using fun i => exists_piece (U i) (ht i)
  choose L hl dl using fun i => exists_piece (B i) (r := r - t i)
    ((Nat.sub_le _ _).trans_eq (hb i).symm)
  have hll : Pairwise fun i j => L i ⟂ L j :=
    fun i j hij => (hbb hij).mono (hl i) (hl j)
  have hRL (i) : R ⟂ L i := (hRB i).mono_right (hl i)
  have hWR (i) : W i ≤ R := (hw i).trans (hu i)
  have hWL (i j) : W i ⟂ L j := (hRL j).mono_left (hWR i)
  let S := R ⊔ ⨆ i, L i
  have hC : finrank ℂ Sᗮ = r := by
    have ht' : (∑ i, finrank ℂ (L i)) + r = Fintype.card V * r := by
      calc
        _ = ∑ i, (finrank ℂ (L i) + t i) := by rw [Finset.sum_add_distrib, htotal]
        _ = ∑ _i : V, r := Finset.sum_congr rfl fun i _ => by
          rw [dl, Nat.sub_add_cancel (htr i)]
        _ = _ := by simp
    have hs : finrank ℂ S = m + ∑ i, finrank ℂ (L i) := by
      rw [show S = R ⊔ ⨆ i, L i from rfl,
        dim_sup_ortho (isOrtho_iSup_right.mpr hRL), hd, dim_iSup_ortho hll]
    have hc := S.finrank_add_finrank_orthogonal
    rw [hs, dim_space] at hc
    apply Nat.add_left_cancel
    exact hc.trans (by rw [add_assoc, ht', add_comm m])
  apply transfer_iff_spaces.mpr
  refine ⟨B, fun i => W i ⊔ L i, Sᗮ, hb, ?_, hC, hbb, ?_, ?_, ?_⟩
  · intro i
    rw [dim_sup_ortho (hWL i i), dw, dl, Nat.add_sub_of_le (htr i)]
  · intro i j hij
    exact isOrtho_sup_left.mpr
      ⟨isOrtho_sup_right.mpr ⟨(hUU hij).mono (hw i) (hw j), hWL i j⟩,
       isOrtho_sup_right.mpr ⟨(hWL j i).symm, hll hij.ne⟩⟩
  · intro i j hij
    exact isOrtho_sup_left.mpr
      ⟨(hRB j).mono_left (hWR i), (hbb hij).mono_left (hl i)⟩
  · intro i
    exact (isOrtho_orthogonal_right S).mono_left (sup_le_sup (hWR i) (le_iSup L i))

end Construct

/-!
## Recovering a packing from a representation

Intersections with the orthogonal complement of the clique can be too
small. The unused part of that complement can all be assigned to one
vertex. This is the only point in the reverse construction needing a vertex.
-/

section Extract

open Module Submodule
open scoped InnerProductSpace

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {G : SimpleGraph V} {D r : ℕ}

/-- Starting with `L`, each new space `X i` adds exactly its dimension
minus the dimension of its intersection with `R`. The noncancellation
argument uses only the off-diagonal cross edges. -/
private theorem growth (B X : V → Submodule ℂ E) (R L : Submodule ℂ E)
    (hR : R = (⨆ i, B i)ᗮ) (hL : L ≤ R) (hU : ∀ i, X i ⊓ R ≤ L)
    (hxb : ∀ ⦃i j⦄, i ≠ j → X i ⟂ B j) (s : Finset V) :
    finrank ℂ ↥(L ⊔ s.sup X) + (∑ i ∈ s, finrank ℂ ↥(X i ⊓ R)) =
      finrank ℂ L + ∑ i ∈ s, finrank ℂ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq, Finset.sum_empty, Finset.sum_empty]
  | @insert i s hi ih =>
    have hLB : L ⟂ B i :=
      (isOrtho_iff_le.mpr (hL.trans_eq hR)).mono_right (le_iSup B i)
    have hold : L ⊔ s.sup X ⟂ B i := by
      refine isOrtho_sup_left.mpr ⟨hLB, Finset.sup_le ?_⟩
      intro j hj
      exact (hxb (show j ≠ i by rintro rfl; contradiction)).le
    have he : X i ⊓ (L ⊔ s.sup X) = X i ⊓ R := by
      refine le_antisymm (le_inf inf_le_left ?_)
        (le_inf inf_le_left ((hU i).trans le_sup_left))
      rw [hR, ← isOrtho_iff_le, isOrtho_iSup_right]
      intro j
      by_cases hij : i = j
      · subst j
        exact hold.mono_left inf_le_right
      exact (hxb hij).mono_left inf_le_left
    have hd := finrank_sup_add_finrank_inf_eq (X i) (L ⊔ s.sup X)
    rw [he] at hd
    rw [Finset.sup_insert, sup_left_comm L, Finset.sum_insert hi, Finset.sum_insert hi]
    omega

variable [Fintype V] [Nonempty V]

/-- Enlarge one vertex by a subspace orthogonal to all the existing spaces.
This operation stays inside `R` and gains the whole dimension of `T`. -/
theorem add_unused {U : V → Submodule ℂ E} {T R : Submodule ℂ E}
    (hu : IsPacking G U) (hur : ∀ i, U i ≤ R) (ht : T ≤ R) (ho : ∀ i, U i ⟂ T) :
    (∑ i, finrank ℂ (U i)) + finrank ℂ T ≤ packingRank G (finrank ℂ R) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let Z := fun i => if i = v then T else ⊥
  have hZ (i) : Z i ≤ T := by
    unfold Z
    split <;> simp
  have hz (i j) : U i ⟂ Z j := (ho i).mono_right (hZ j)
  have hp : Pairwise fun i j => Z i ⟂ Z j := by
    intro i j hij
    by_cases hi : i = v
    · have hj : j ≠ v := fun hj => hij (hi.trans hj.symm)
      simp [Z, hj]
    simp [Z, hi]
  apply (le_packingRank_iff_inside R rfl).mpr
  refine ⟨fun i => U i ⊔ Z i, fun i => sup_le (hur i) ((hZ i).trans ht), ?_, ?_⟩
  · intro i j hij
    exact isOrtho_sup_left.mpr ⟨isOrtho_sup_right.mpr ⟨hu hij, hz i j⟩,
      isOrtho_sup_right.mpr ⟨(hz j i).symm, hp hij.ne⟩⟩
  · have he : ∑ i, finrank ℂ (Z i) = finrank ℂ T := by
      rw [Finset.sum_eq_single v]
      · rw [show Z v = T by simp [Z]]
      · intro j _ hj
        simp [Z, hj]
      · simp
    simp_rw [fun i => dim_sup_ortho (hz i i)]
    rw [Finset.sum_add_distrib, he]

/-- A common-rank representation determines the unused dimension exactly.
The recovered packing may have total rank greater than `r`. -/
theorem packing_of_representation (h : HasRepresentation (transfer G) D r) :
    ∃ m : ℕ, D = Fintype.card V * r + m ∧ r ≤ packingRank G m := by
  obtain ⟨B, X, C, hb, hx, hc, hbb, hxx, hxb, hxc⟩ := transfer_iff_spaces.mp h
  let R := (⨆ i, B i)ᗮ
  let U := fun i => X i ⊓ R
  let L := ⨆ i, U i
  have hD : Fintype.card V * r + finrank ℂ R = D := by
    have hd := (⨆ i, B i).finrank_add_finrank_orthogonal
    rw [dim_blocks hbb hb, dim_space] at hd
    exact hd
  have hLR : L ≤ R := iSup_le fun _ => inf_le_right
  have hLC : L ⟂ C := isOrtho_iSup_left.mpr fun i => (hxc i).mono_left inf_le_left
  have hY : L ⊔ Finset.univ.sup X ⟂ C :=
    isOrtho_sup_left.mpr ⟨hLC, Finset.sup_le fun i _ => (hxc i).le⟩
  have hbound := finrank_add_finrank_le_of_disjoint hY.disjoint
  rw [hc, dim_space] at hbound
  have he := growth B X R L rfl hLR (fun i => le_iSup U i) hxb Finset.univ
  rw [Finset.sum_congr rfl (fun i _ => hx i), Finset.sum_const, smul_eq_mul,
    Finset.card_univ] at he
  have hu : IsPacking G U :=
    fun _ _ hij => (hxx hij).mono inf_le_left inf_le_left
  let T := Lᗮ ⊓ R
  have ht : finrank ℂ L + finrank ℂ T = finrank ℂ R :=
    finrank_add_inf_finrank_orthogonal hLR
  have ho (i) : U i ⟂ T :=
    (isOrtho_orthogonal_right L).mono (le_iSup U i) inf_le_left
  refine ⟨finrank ℂ R, hD.symm, le_trans ?_
    (add_unused hu (fun _ => inf_le_right) (show T ≤ R from inf_le_right) ho)⟩
  change finrank ℂ ↥(L ⊔ Finset.univ.sup X) + (∑ i, finrank ℂ (U i)) =
    finrank ℂ L + Fintype.card V * r at he
  omega

end Extract

/-! ## Finite maxima, minima, and the two endpoints -/

section Extrema

open BoundaryDomains Module Submodule
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D m r : ℕ}

theorem packingRank_le (G : SimpleGraph V) (m : ℕ) :
    packingRank G m ≤ Fintype.card V * m := by
  obtain ⟨P, _, he⟩ := peakRank_attained .complex G.Adj m (le_refl 0)
  exact he.ge.trans (totalRank_le P)

@[simp] theorem packingRank_zero (G : SimpleGraph V) : packingRank G 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using packingRank_le G 0)

theorem packingRatio_le (G : SimpleGraph V) (hm : 0 < m) :
    (packingRank G m : ℝ) / m ≤ packingNumber G := by
  obtain ⟨P, hp, he⟩ := peakRank_attained .complex G.Adj m (le_refl 0)
  have h := hp.le_envelope hm
  rw [score, he] at h
  exact h

theorem packingNumber_le {a : ℝ}
    (h : ∀ m : ℕ, 0 < m → (packingRank G m : ℝ) / m ≤ a) : packingNumber G ≤ a := by
  apply envelope_le le_rfl
  intro m hm P hp
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp.le_peakRank) (Nat.cast_nonneg m)).trans
    (h m hm)

/-- A direct identification of the BD endpoint with the packing supremum. -/
theorem packingNumber_eq_sSup (G : SimpleGraph V) :
    packingNumber G = sSup {x : ℝ | ∃ m : ℕ, 0 < m ∧ (packingRank G m : ℝ) / m = x} := by
  let S : Set ℝ := {x | ∃ m : ℕ, 0 < m ∧ (packingRank G m : ℝ) / m = x}
  have hu : packingNumber G ∈ upperBounds S := by
    rintro _ ⟨m, hm, rfl⟩
    exact packingRatio_le G hm
  exact le_antisymm
    (packingNumber_le fun m hm => le_csSup (show BddAbove S from ⟨_, hu⟩) ⟨m, hm, rfl⟩)
    (csSup_le (show S.Nonempty from ⟨_, 1, Nat.one_pos, rfl⟩) hu)

theorem packingNumber_le_card (G : SimpleGraph V) :
    packingNumber G ≤ Fintype.card V :=
  envelope_le le_rfl fun _ _ P _ => score_le P

theorem rankDimension_spec (G : SimpleGraph V) (r : ℕ) :
    HasRepresentation G (rankDimension G r) r :=
  Nat.sInf_mem (s := {D | HasRepresentation G D r}) ⟨_, trivial_representation G r⟩

omit [Fintype V] in
theorem HasRepresentation.minimal (h : HasRepresentation G D r) :
    rankDimension G r ≤ D :=
  Nat.sInf_le (s := {D | HasRepresentation G D r}) h

theorem rankDimension_le (G : SimpleGraph V) (r : ℕ) :
    rankDimension G r ≤ Fintype.card V * r :=
  (trivial_representation G r).minimal

theorem ratios_nonempty (G : SimpleGraph V) : (ratios G).Nonempty :=
  ⟨_, _, 1, Nat.one_pos, trivial_representation G 1, rfl⟩

theorem le_xiF {a : ℝ}
    (h : ∀ D r : ℕ, 0 < r → HasRepresentation G D r → a ≤ (D : ℝ) / r) : a ≤ xiF G := by
  refine le_csInf (ratios_nonempty G) ?_
  rintro _ ⟨D, r, hr, hD, rfl⟩
  exact h D r hr hD

/-- The two standard conventions for projective rank agree. -/
theorem xiF_eq_sInf (G : SimpleGraph V) :
    xiF G = sInf {x : ℝ | ∃ r : ℕ, 0 < r ∧ (rankDimension G r : ℝ) / r = x} := by
  let S : Set ℝ := {x | ∃ r : ℕ, 0 < r ∧ (rankDimension G r : ℝ) / r = x}
  have hl : xiF G ∈ lowerBounds S := by
    rintro _ ⟨r, hr, rfl⟩
    exact (rankDimension_spec G r).rank_bound hr
  refine le_antisymm (le_csInf (show S.Nonempty from ⟨_, 1, Nat.one_pos, rfl⟩) hl) ?_
  apply le_xiF
  intro D r hr hD
  exact (csInf_le (show BddBelow S from ⟨_, hl⟩) ⟨r, hr, rfl⟩).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hD.minimal) (Nat.cast_nonneg _))

theorem attained_iff_minimum (G : SimpleGraph V) :
    Attained G ↔ ∃ r : ℕ, 0 < r ∧ (rankDimension G r : ℝ) / r = xiF G := by
  constructor
  · rintro ⟨D, r, hr, hD, he⟩
    exact ⟨r, hr, le_antisymm ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hD.minimal)
      (Nat.cast_nonneg _)).trans_eq he) ((rankDimension_spec G r).rank_bound hr)⟩
  · rintro ⟨r, hr, he⟩
    exact ⟨_, r, hr, rankDimension_spec G r, he⟩

variable [Nonempty V]

/-- One vertex can use the entire ambient space. -/
theorem dim_le_packingRank (G : SimpleGraph V) (m : ℕ) : m ≤ packingRank G m := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let U := fun i : V => if i = v then (⊤ : Submodule ℂ (Space m)) else ⊥
  refine le_packingRank_iff.mpr ⟨U, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = v
    · have hj : j ≠ v := fun hj => hij.ne (hi.trans hj.symm)
      simp [U, hj]
    simp [U, hi]
  · apply le_trans _ (Finset.single_le_sum (f := fun i => finrank ℂ (U i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    rw [show U v = ⊤ by simp [U], finrank_top, dim_space]

theorem one_le_packingNumber (G : SimpleGraph V) : 1 ≤ packingNumber G := by
  have h := packingRatio_le G Nat.one_pos
  rw [Nat.cast_one, div_one] at h
  exact le_trans (by exact_mod_cast dim_le_packingRank G 1) h

theorem packingNumber_pos (G : SimpleGraph V) : 0 < packingNumber G :=
  zero_lt_one.trans_le (one_le_packingNumber G)

theorem packingBudget_spec (G : SimpleGraph V) (hr : 0 < r) :
    0 < packingBudget G r ∧ r ≤ packingRank G (packingBudget G r) :=
  Nat.sInf_mem (s := {m | 0 < m ∧ r ≤ packingRank G m}) ⟨r, hr, dim_le_packingRank G r⟩

theorem one_le_xiF (G : SimpleGraph V) : 1 ≤ xiF G := by
  apply le_xiF
  intro D r hr hD
  exact (one_le_div (by positivity : 0 < (r : ℝ))).mpr (Nat.cast_le.mpr hD.rank_le)

end Extrema

/-!
## The complex specialization of Boundary Domains II

Only the complex, zero-tolerance identity is needed. It has no number-field
hypothesis. Keep the exact order identity as well as the limiting value.
-/

section Compilation

open BoundaryDomains
open scoped Classical

/-- A single finite nonempty graph realizes the list at all orders `11*d`. -/
theorem compile_packing {I J : Type} [Fintype J] (L : J → Program.Expr I) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧
      packingNumber G = Q - Program.best .complex L 0 ∧
      ∀ d : ℕ, 0 < d → (packingRank G (11 * d) : ℝ) / (↑(11 * d : ℕ)) =
        Q - Program.price .complex L d 0 := by
  obtain ⟨p, G, hfinite, hstrict, _⟩ := Compiler.compiled_endpoints L
  have hn : Nonempty (Compiler.Sharp p (2^240)) :=
    ⟨.inr (⟨0, Short.rows_nonempty L⟩, 0)⟩
  refine ⟨_, inferInstance, hn, G, Compiler.quota p (2^240), Compiler.sharp_size p _,
    ?_, ?_⟩
  · rw [← hstrict, sub_sub_cancel]
  · intro d hd
    rw [← hfinite d hd, sub_sub_cancel, optimum_eq_peakRank _ _ _ le_rfl]

/-- For each nonnegative real algebraic input, the complex packing number
can be prescribed up to subtraction from an integer. -/
theorem algebraic_packing {x : ℝ} (hx : 0 ≤ x) (ha : IsAlgebraic ℚ x) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - x := by
  obtain ⟨I, J, _, _, L, _, _, hcost, _⟩ := Program.shared_cost hx ha
  obtain ⟨V, f, e, G, Q, hn, hp, _⟩ := compile_packing L
  exact ⟨V, f, e, G, Q, hn, hp.trans (congrArg (fun a => (Q : ℝ) - a) (hcost .complex))⟩

end Compilation

/-!
## Exact rounding in the original complex dimension

A positive contraction is a defect of a unitary of the same size. This lets
the five-effect theorem realize a nonintegral scalar sum without passing to
a rational approximation or multiplying the dimension.
-/

section Effects

open BoundaryDomains Matrix BoundaryDomains.Program BoundaryDomains.Forms
  BoundaryDomains.Rounding BoundaryDomains.Clock.Curve
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ} {x : ℝ}

private theorem defect_rotate (W : Frame d) (Z : Square d) :
    defect (W.val * Z * W.valᴴ) = W.val * defect Z * W.valᴴ := by
  rw [defect, defect, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    frame_back, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc _ Zᴴ]

/-- In each spectral coordinate use the phase with real part `1 - 2*x`. -/
theorem effect_as_defect {A : Square d} (h : Effect A) :
    ∃ U : Square d, U ∈ unitary (Square d) ∧ defect U = A := by
  obtain ⟨W, a, rfl, ha⟩ := effect_spectrum h
  let Z := diagonal fun i => phaseAt (a i)
  have hz : Z ∈ unitary (Square d) := scalar_unitary fun i => phase_unit (ha i)
  have he : defect Z = diagonal fun i => (a i : ℂ) := by
    unfold Z
    rw [defect, diagonal_conjTranspose, ← diagonal_one,
      ← diagonal_smul, diagonal_sub, diagonal_sub, ← diagonal_smul, diagonal_eq_diagonal_iff]
    intro i
    simpa only [Pi.smul_apply, Pi.star_apply, smul_eq_mul, mul_one] using phase_defect (a i)
  refine ⟨W.val * Z * W.valᴴ, ?_, ?_⟩
  · exact (W * (⟨Z, hz⟩ : Frame d) * star W).property
  · rw [defect_rotate, he]
    rfl

private theorem scalar_effect (d : ℕ) (h : x ∈ Set.Icc (0 : ℝ) 1) :
    Effect ((x : ℂ) • (1 : Square d)) := by
  have h₀ : 0 ≤ (x : ℂ) := (RCLike.ofReal_nonneg (K := ℂ)).mpr h.1
  have h₁ : 0 ≤ (1 : ℂ) - x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr h.2)
  refine ⟨PosSemidef.one.smul h₀, ?_⟩
  simpa only [sub_smul, one_smul] using (PosSemidef.one : (1 : Square d).PosSemidef).smul h₁

/-- The first five defects sum to `x I` and their ranks add to `⌈x d⌉`,
including in dimension one. -/
theorem five_defects (d : ℕ) (hl : 2 ≤ x) (hr : x ≤ 3) :
    ∃ U : Fin 5 → Square d, (∀ i, U i ∈ unitary (Square d)) ∧
      (∑ i, defect (U i)) = (x : ℂ) • (1 : Square d) ∧
      (∑ i, (defect (U i)).rank) = ⌈x * d⌉₊ := by
  have hx : x - 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨Y, hy, hs, ht⟩ := five_effects (scalar_effect d hx)
  choose U hu he using fun i => effect_as_defect (hy i)
  refine ⟨U, hu, ?_, ?_⟩
  · simp_rw [he]
    rw [hs, Complex.ofReal_sub, Complex.ofReal_ofNat, sub_smul, two_smul]
    abel
  · have tr : (((x - 2 : ℝ) : ℂ) • (1 : Square d)).trace.re = (x - 2) * d := by
      rw [← resolve_const (1 : Frame d), resolve_trace]
      simp
      ring
    simp_rw [he]
    rw [ht, tr, add_comm, ← Nat.ceil_add_natCast (mul_nonneg hx.1 (Nat.cast_nonneg _))]
    congr 1
    push_cast
    ring

/-- Fill the two remaining variables with scalar defects. Both residuals
in the BD shared program vanish on this same seven-tuple. -/
theorem shared_witness (a : IntervalTest) (hi : (a.lo : ℝ) < x ∧ x < a.hi)
    (hp : Polynomial.aeval x a.poly ∈ Set.Icc (0 : ℝ) 1)
    (hl : 2 ≤ x) (hr : x ≤ 3) (d : ℕ) :
    ∃ X : Table SharedVar d, Feasible .complex X ∧
      numerator (shared a) 0 X = ⌈x * d⌉₊ := by
  obtain ⟨U, hu, hs, ht⟩ := five_defects d hl hr
  let t := (x - a.lo) / ((a.hi : ℝ) - a.lo)
  have hdiff := sub_pos.mpr (hi.1.trans hi.2)
  have hv : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hi.1.le) hdiff.le,
      (div_le_one hdiff).mpr (sub_le_sub_right hi.2.le _)⟩
  obtain ⟨V, hV, eV⟩ := effect_as_defect (scalar_effect d hv)
  obtain ⟨W, hW, eW⟩ := effect_as_defect (scalar_effect d hp)
  let X : Table SharedVar d := Sum.elim U (fun b => if b then W else V)
  have hX : Feasible .complex X := by
    rintro (i | b)
    · exact ⟨hu i, fun _ _ => trivial⟩
    · cases b
      · exact ⟨hV, fun _ _ => trivial⟩
      · exact ⟨hW, fun _ _ => trivial⟩
  have ec : eval X (centralTest a) = (x : ℂ) • (1 : Square d) := by
    have eq : (a.lo : ℝ) + (a.hi - (a.lo : ℝ)) * t = x := by
      unfold t
      rw [mul_div_cancel₀ _ hdiff.ne', add_sub_cancel]
    rw [central_value, show X (.inr false) = V from rfl, eV, smul_smul, ← add_smul]
    exact congrArg (fun z : ℂ => z • (1 : Square d)) (by exact_mod_cast eq)
  have ep : eval X (plug a.poly (centralTest a)) = defect (X (.inr true)) := by
    have he : eval X (centralTest a) = resolve 1 (fun _ => x) :=
      ec.trans (resolve_const _ _).symm
    rw [eval_plug _ _ _ _ _ he, resolve_const, show X (.inr true) = W from rfl, eW]
  refine ⟨X, hX, ?_⟩
  have es : (∑ i : Fin 5, defect (X (.inl i))) = eval X (centralTest a) := hs.trans ec.symm
  rw [shared_charge, ep, es, sub_self, sub_self, rank_zero]
  simpa only [Nat.mul_zero, Nat.add_zero, X, Sum.elim_inl] using ht

/-- The trace lower bound for the shared program is sharp after one ceiling. -/
theorem shared_price_exact (a : IntervalTest) (ha : Isolates a x)
    (hl : 2 ≤ x) (hr : x ≤ 3) (d : ℕ) :
    price .complex (shared a) d 0 = (⌈x * d⌉₊ : ℝ) / d := by
  apply le_antisymm
  · obtain ⟨X, hX, he⟩ := shared_witness a ha.inside (ha.pos x le_rfl ha.inside.2.le) hl hr d
    rw [← he]
    exact price_le _ _ hX
  · obtain ⟨X, hX, he⟩ := price_attained .complex (shared a) d 0
    rw [← he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_le.mpr (shared_lower a ha hX)))
      (Nat.cast_nonneg _)

end Effects

/-! ## Transporting exact ceilings through the complex compiler -/

section Ceiling

open BoundaryDomains BoundaryDomains.Program Filter

variable {V : Type*} [Fintype V] {x : ℝ}

/-- Taking `k` copies on the diagonal preserves exact edge orthogonality. -/
theorem packingRank_multiple (G : SimpleGraph V) (k m : ℕ) :
    k * packingRank G m ≤ packingRank G (k * m) := by
  obtain ⟨P, hP, he⟩ := peakRank_attained .complex G.Adj m le_rfl
  rw [Nat.mul_comm k m, Nat.mul_comm k, packingRank, ← he]
  refine le_trans (le_of_eq ?_) (hP.amplified k).le_peakRank
  simp only [totalRank, fun i => amplify_rank k (hP.proj i), Finset.sum_mul]

/-- A ceiling in the unnormalized numerator loses less than one unit. -/
theorem best_of_ceiling {I J : Type} [Fintype J] (L : J → Program.Expr I) (hx : 0 ≤ x)
    (h : ∀ d : ℕ, 0 < d → price .complex L d 0 = (⌈x * d⌉₊ : ℝ) / d) :
    best .complex L 0 = x := by
  apply best_of_rate (k := 1) Nat.one_pos
  · intro d hd
    rw [h d hd, le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    rw [one_mul, h d hd, div_le_iff₀ (by positivity), add_mul,
      div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (mul_nonneg hx (Nat.cast_nonneg _))).le

/-- A single natural-valued cost function controls all positive dimensions.
Keep addition on the left to record that no natural subtraction truncates. -/
theorem compile_numerator {I J : Type} [Fintype J] (L : J → Program.Expr I)
    (c : ℕ → ℕ) (hb : best .complex L 0 = x)
    (h : ∀ d : ℕ, 0 < d → price .complex L d 0 = (c d : ℝ) / d) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - x ∧
      (∀ d : ℕ, 0 < d → packingRank G (11 * d) + 11 * c d = 11 * (Q * d)) ∧
      ∀ m : ℕ, 0 < m → packingRank G m + c m ≤ Q * m := by
  obtain ⟨V, f, e, G, Q, hn, hp, ht⟩ := compile_packing L
  rw [hb] at hp
  have exactRank (d : ℕ) (hd : 0 < d) :
      packingRank G (11 * d) + 11 * c d = 11 * (Q * d) := by
    have hv := ht d hd
    rw [h d hd] at hv
    have he : (packingRank G (11 * d) : ℝ) + 11 * c d = 11 * ((Q : ℝ) * d) := by
      push_cast at hv
      rw [div_eq_iff (by positivity : (11 : ℝ) * d ≠ 0), sub_mul,
        mul_comm (11 : ℝ) (d : ℝ), ← mul_assoc (_ / (d : ℝ)) (d : ℝ) 11,
        div_mul_cancel₀ _ (by positivity)] at hv
      linarith
    exact_mod_cast he
  refine ⟨V, f, e, G, Q, hn, hp, exactRank, fun m hm => ?_⟩
  have hu := packingRank_multiple G 11 m
  have he := exactRank m hm
  omega

theorem compile_ceiling {I J : Type} [Fintype J] (L : J → Program.Expr I) (hx : 0 ≤ x)
    (h : ∀ d : ℕ, 0 < d → price .complex L d 0 = (⌈x * d⌉₊ : ℝ) / d) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - x ∧
      (∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈x * d⌉₊ = 11 * (Q * d)) ∧
      ∀ m : ℕ, packingRank G m + ⌈x * m⌉₊ ≤ Q * m := by
  obtain ⟨V,f,e,G,Q,hn,hp,he,hu⟩ :=
    compile_numerator L (fun d => ⌈x * d⌉₊) (best_of_ceiling L hx h) h
  refine ⟨V, f, e, G, Q, hn, hp, fun d => ?_, fun m => ?_⟩
  · cases d with
    | zero => simp
    | succ d => exact he _ (Nat.succ_pos d)
  · cases m with
    | zero => simp
    | succ m => exact hu _ (Nat.succ_pos m)

/-- The exact profile is available for every algebraic parameter in [2,3). -/
theorem algebraic_ceiling (ha : IsAlgebraic ℚ x) (hl : 2 ≤ x) (hr : x < 3) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - x ∧
      (∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈x * d⌉₊ = 11 * (Q * d)) ∧
      ∀ m : ℕ, packingRank G m + ⌈x * m⌉₊ ≤ Q * m := by
  obtain ⟨a, hi⟩ := isolating_test ha hl hr
  exact compile_ceiling (shared a) (by linarith : 0 ≤ x)
    fun d _ => shared_price_exact a hi hl hr.le d

end Ceiling

/-! ## The quadratic test and its one-sided trace bound

The central spectrum reaches 3. We only isolate the first root up to 5/2,
since the lower bound uses negativity strictly to the left of that root.
-/

section Quadratic

open BoundaryDomains Matrix BoundaryDomains.Program BoundaryDomains.Forms
  BoundaryDomains.Rounding
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ}

theorem lambda_interval : 2 < lambda ∧ lambda < 5/2 := by
  have h₁ := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have h₂ : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold lambda
  constructor <;> linarith

theorem lambda_irrational : Irrational lambda := by
  simpa [lambda] using (irrational_sqrt_two.natCast_sub 10).div_natCast
    (by decide : (4 : ℕ) ≠ 0)

theorem quadratic_value (b : ℚ) (z : ℝ) :
    Polynomial.aeval z (quadraticTest b).poly = 1 / 4 * (2 - (10 - 4 * z)^2) := by
  norm_num [quadraticTest]

private theorem isolate_left : Isolates (quadraticTest (5/2)) lambda := by
  refine ⟨by norm_num [quadraticTest], by norm_num [quadraticTest], ?_, ?_, ?_⟩
  · norm_num [quadraticTest]
    exact lambda_interval
  · intro z _ hz
    rw [quadratic_value]
    have h : Real.sqrt 2 < 10 - 4 * z := by unfold lambda at hz; linarith
    have hs := pow_lt_pow_left₀ h (Real.sqrt_nonneg 2) (by decide : (2 : ℕ) ≠ 0)
    rw [Real.sq_sqrt (by norm_num)] at hs
    linarith
  · intro z hz hb
    norm_num [quadraticTest] at hb
    rw [quadratic_value]
    have h : 10 - 4 * z ≤ Real.sqrt 2 := by unfold lambda at hz; linarith
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 10 - 4 * z) h 2
    rw [Real.sq_sqrt (by norm_num)] at hs
    constructor <;> linarith [sq_nonneg (10 - 4 * z)]

theorem quadratic_center (X : Table SharedVar d) :
    eval X (centralTest (quadraticTest 3)) =
      (2 : ℂ) • (1 : Square d) + defect (X (.inr false)) := by
  rw [central_value]
  norm_num [quadraticTest]

theorem quadratic_spectrum {X : Table SharedVar d} (hX : Feasible .complex X) :
    ∃ (U : Frame d) (z : Fin d → ℝ),
      eval X (centralTest (quadraticTest 3)) = resolve U z ∧
        ∀ k, 2 ≤ z k ∧ z k ≤ 3 := by
  obtain ⟨U,u,hu,hi⟩ := effect_spectrum (defect_effect (hX (.inr false)).1)
  refine ⟨U, fun k => 2 + u k, ?_, fun k => ?_⟩
  · rw [quadratic_center, hu, ← resolve_add, resolve_const, Complex.ofReal_ofNat]
  · constructor <;> linarith [(hi k).1, (hi k).2]

/-- The second root of the polynomial imposes no extra hypothesis on Z. -/
theorem quadratic_lower {X : Table SharedVar d} (hX : Feasible .complex X) :
    lambda * d ≤ numerator (shared (quadraticTest 3)) 0 X := by
  obtain ⟨U,z,he,hz⟩ := quadratic_spectrum hX
  have h₁ := trace_above U z (fun k => le_trans (by norm_num) (hz k).1)
    _ isolate_left (defect_effect (hX (.inr true)).1).1
    (fun k => by simpa [quadraticTest] using (hz k).1)
  have h₂ := trace_sites (fun i => defect (X (.inl i)))
    (fun i => defect_effect (hX (.inl i)).1) U z
    (fun k => (hz k).2.trans (by norm_num))
  rw [shared_charge,eval_plug _ _ _ U z he,he]
  rw [show (quadraticTest (5/2)).poly = (quadraticTest 3).poly from rfl] at h₁
  push_cast at h₂ ⊢
  refine h₁.trans ?_
  have hh := mul_le_mul_of_nonneg_right (by linarith [lambda_interval.2] : lambda ≤ 5)
    (Nat.cast_nonneg (α := ℝ) (resolve U
      (fun k => Polynomial.aeval (z k) (quadraticTest 3).poly) - defect (X (.inr true))).rank)
  linarith [Nat.cast_nonneg (α := ℝ) ((∑ i : Fin 5, defect (X (.inl i))) - resolve U z).rank]

theorem quadratic_witness (d : ℕ) :
    ∃ X : Table SharedVar d, Feasible .complex X ∧
      numerator (shared (quadraticTest 3)) 0 X = ⌈lambda * d⌉₊ := by
  have hl := lambda_interval.1
  have hr : lambda < 3 := by linarith [lambda_interval.2]
  refine shared_witness _ ?_ ?_ hl.le hr.le d
  · norm_num [quadraticTest]
    exact ⟨hl, hr⟩
  · rw [quadratic_value, show 10 - 4 * lambda = Real.sqrt 2 by unfold lambda; ring,
      Real.sq_sqrt (by norm_num)]
    norm_num

theorem quadratic_price (d : ℕ) :
    price .complex (shared (quadraticTest 3)) d 0 = (⌈lambda * d⌉₊ : ℝ) / d := by
  apply le_antisymm
  · obtain ⟨X, hX, he⟩ := quadratic_witness d
    rw [← he]
    exact price_le _ _ hX
  · obtain ⟨X, hX, he⟩ := price_attained .complex (shared (quadraticTest 3)) d 0
    rw [← he]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.ceil_le.mpr (quadratic_lower hX))) (Nat.cast_nonneg _)

end Quadratic

/-! ## Identifying the compiled numerator with the original integer cost -/

section Seven

open BoundaryDomains BoundaryDomains.Program BoundaryDomains.Forms Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ}

private theorem scalar_rank {c : ℂ} (hc : c ≠ 0) (A : Square d) : (c • A).rank = A.rank := by
  have h : c • A = (c • (1 : Square d)) * A := by rw [Matrix.smul_mul, one_mul]
  rw [h, rank_mul_eq_right_of_det_ne_zero _ _ (by simp [hc])]

theorem site_rank {T : Square d} (h : T ∈ unitary (Square d)) :
    (defect T).rank = (1 - T).rank := by
  have he : defect T = (1/4:ℂ) • ((1-T)ᴴ * (1-T)) := by
    rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, show Tᴴ * T = 1 from h.1, defect]
    module
  rw [he, scalar_rank (by norm_num), rank_conjTranspose_mul_self]

private theorem polynomial_matrix (U : Frame d) (z : Fin d → ℝ) :
    resolve U (fun k => Polynomial.aeval (z k) (quadraticTest 3).poly) =
    (1/4 : ℂ) • ((2 : ℂ) • (1 : Square d) -
      ((10 : ℂ) • (1 : Square d) - (4 : ℂ) • resolve U z)^2) := by
  simp_rw [quadratic_value, pow_two]
  rw [← resolve_mul, ← resolve_sub, ← resolve_mul, ← resolve_sub, ← resolve_mul,
    resolve_const, resolve_const, resolve_const, resolve_const, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.one_mul]
  push_cast
  rfl

theorem residual_rank {X : Table SharedVar d} (hX : Feasible .complex X) :
    (eval X (plug (quadraticTest 3).poly (centralTest (quadraticTest 3))) -
        defect (X (.inr true))).rank =
      ((X (.inr false) + (X (.inr false))ᴴ)^2 - X (.inr true) - (X (.inr true))ᴴ).rank := by
  obtain ⟨U,z,he,_⟩ := quadratic_spectrum hX
  have ha : (10 : ℂ) • (1 : Square d) - (4 : ℂ) • resolve U z =
      X (.inr false) + (X (.inr false))ᴴ := by
    rw [← he, quadratic_center, defect]
    module
  rw [eval_plug _ _ _ U z he, polynomial_matrix, ha]
  refine Eq.trans ?_ (scalar_rank (by norm_num : (-1/4 : ℂ) ≠ 0) _)
  congr 1
  rw [defect]
  module

theorem sum_rank (X : Table SharedVar d) :
    ((∑ i : Fin 5, defect (X (.inl i))) - eval X (centralTest (quadraticTest 3))).rank =
      (X (.inr false) + (X (.inr false))ᴴ -
        ∑ i : Fin 5, (X (.inl i) + (X (.inl i))ᴴ)).rank := by
  rw [quadratic_center]
  refine Eq.trans ?_ (scalar_rank (by norm_num : (1/4 : ℂ) ≠ 0) _)
  congr 1
  simp only [Fin.sum_univ_five, defect]
  module

theorem seven_charge {X : Table SharedVar d} (hX : Feasible .complex X) :
    numerator (shared (quadraticTest 3)) 0 X =
      sevenCost (fun i => X (.inl i)) (X (.inr false)) (X (.inr true)) := by
  rw [shared_charge, sevenCost, residual_rank hX, sum_rank]
  simp_rw [fun i => site_rank (hX (.inl i)).1]

end Seven

/-! ## A one-rank obstruction on every nonzero finite-dimensional space -/

section Obstruction

open BoundaryDomains Matrix Module Module.End
open scoped Matrix

/-- A root of unity and its inverse are algebraic integers. Their sum cannot be 1/2. -/
theorem no_torsion_half {t : ℂ} (ht : 2 * (t + t⁻¹) = 1)
    {a : ℕ} (ha : 0 < a) : t^a ≠ 1 := by
  intro he
  have hi : IsIntegral ℤ t := IsIntegral.of_pow ha (by rw [he]; exact isIntegral_one)
  have hj : IsIntegral ℤ t⁻¹ := IsIntegral.of_pow ha
    (by rw [inv_pow, he, inv_one]; exact isIntegral_one)
  have h : IsIntegral ℤ (1/2 : ℚ) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    rw [map_div₀, map_one, map_ofNat, show (1/2:ℂ) = t + t⁻¹ by
      rw [div_eq_iff (by norm_num), mul_comm, ht]]
    exact hi.add hj
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  have hq : (n : ℚ) * 2 = 1 := (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mp hn
  have hz : n * 2 = 1 := by exact_mod_cast hq
  omega

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

private theorem det_ne_zero (U : End ℂ E) (hu : Function.Injective U) :
    LinearMap.det U ≠ 0 :=
  ((U.isUnit_iff_isUnit_det).mp ((U.isUnit_iff_ker_eq_bot).mpr
    (LinearMap.ker_eq_bot.mpr hu))).ne_zero

omit [FiniteDimensional ℂ E] in
private theorem preserves_eigenspace (T U : End ℂ E) (t : ℂ)
    (hc : U ∘ₗ T = T ∘ₗ U) :
    ∀ x ∈ eigenspace T t, U x ∈ eigenspace T t := by
  intro x hx
  have h := LinearMap.congr_fun hc x
  simp only [LinearMap.comp_apply, mem_eigenspace_iff.mp hx, map_smul] at h
  exact mem_eigenspace_iff.mpr h.symm

/-- Restrict the twisted commutation relation to one eigenspace of T.
Taking determinants there forces a nonzero power of the eigenvalue to be one. -/
theorem twist_obstruction [Nontrivial E] (T S U V : End ℂ E)
    (hs : S ∘ₗ T = LinearMap.id) (hu : Function.Injective U) (hv : Function.Injective V)
    (h₁ : (2 : ℂ) • (T + S) = LinearMap.id)
    (h₂ : U ∘ₗ T = T ∘ₗ U) (h₃ : V ∘ₗ T = T ∘ₗ V)
    (h₄ : U ∘ₗ V = (T ∘ₗ V) ∘ₗ U) : False := by
  have hd : T.charpoly.degree ≠ 0 := by
    intro h
    have hn : T.charpoly.natDegree = 0 := by simp [Polynomial.natDegree, h]
    rw [T.charpoly_natDegree] at hn
    exact (finrank_pos (R := ℂ) (M := E)).ne' hn
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root T.charpoly hd
  have he := (hasEigenvalue_iff_isRoot_charpoly T t).mpr ht
  let W := eigenspace T t
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr he
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  have htx := hx.apply_eq_smul
  have hst := LinearMap.congr_fun hs x
  simp only [LinearMap.comp_apply, htx, map_smul, LinearMap.id_apply] at hst
  have ht₀ : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hst
    exact hx.2 hst.symm
  have hsx : S x = t⁻¹ • x := by
    exact (inv_smul_smul₀ ht₀ _).symm.trans (congrArg (t⁻¹ • ·) hst)
  have half : 2 * (t + t⁻¹) = 1 := by
    apply smul_left_injective ℂ hx.2
    simpa only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, htx, hsx,
      one_smul, add_smul, mul_smul] using LinearMap.congr_fun h₁ x
  let A : End ℂ W := U.restrict (preserves_eigenspace T U t h₂)
  let B : End ℂ W := V.restrict (preserves_eigenspace T V t h₃)
  have ha : LinearMap.det A ≠ 0 := det_ne_zero A fun _ _ h =>
    Subtype.ext (hu (congrArg Subtype.val h))
  have hb : LinearMap.det B ≠ 0 := det_ne_zero B fun _ _ h =>
    Subtype.ext (hv (congrArg Subtype.val h))
  have rel : A ∘ₗ B = t • (B ∘ₗ A) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact (LinearMap.congr_fun h₄ y.val).trans (mem_eigenspace_iff.mp (B (A y)).property)
  have hdet := congrArg LinearMap.det rel
  rw [LinearMap.det_smul, LinearMap.det_comp, LinearMap.det_comp,
    mul_comm (LinearMap.det B) (LinearMap.det A)] at hdet
  apply no_torsion_half half (finrank_pos (R := ℂ) (M := W))
  exact mul_right_cancel₀ (mul_ne_zero ha hb) (hdet.symm.trans (one_mul _).symm)

end Obstruction

/-! ## A cyclic shift with a single defective column -/

section Twist

open BoundaryDomains Matrix BoundaryDomains.Clock.Curve
open scoped Matrix

variable {d : ℕ}

private theorem lin_injective {T : Square d} (h : T ∈ unitary (Square d)) :
    Function.Injective (toLin' T) := by
  have he : toLin' Tᴴ ∘ₗ toLin' T = LinearMap.id := by
    rw [← toLin'_mul, show Tᴴ * T = 1 from h.1, toLin'_one]
  exact Function.LeftInverse.injective (g := toLin' Tᴴ) (fun x => LinearMap.congr_fun he x)

private theorem eq_of_rank {A B : Square d} (h : (A - B).rank = 0) : A = B := by
  by_contra hn
  exact (positive_rank_of_ne_zero (sub_ne_zero.mpr hn)).ne' h

/-- All four residuals cannot vanish simultaneously. -/
theorem twist_lower (hd : 0 < d) {T U V : Square d} (ht : T ∈ unitary (Square d))
    (hu : U ∈ unitary (Square d)) (hv : V ∈ unitary (Square d)) :
    1 ≤ twistCost T U V := by
  have : NeZero d := ⟨hd.ne'⟩
  by_contra! h
  unfold twistCost at h
  have h₁ : (2 : ℂ) • (T + Tᴴ) = 1 := eq_of_rank (by omega)
  have h₂ : U * T = T * U := eq_of_rank (by omega)
  have h₃ : V * T = T * V := eq_of_rank (by omega)
  have h₄ : U * V = T * V * U := eq_of_rank (by omega)
  apply twist_obstruction (toLin' T) (toLin' Tᴴ) _ _ _ (lin_injective hu) (lin_injective hv)
  · simpa only [map_smul, map_add, toLin'_one] using congrArg toLin' h₁
  · rw [← toLin'_mul, ← toLin'_mul, h₂]
  · rw [← toLin'_mul, ← toLin'_mul, h₃]
  · rw [← toLin'_mul, ← toLin'_mul, ← toLin'_mul, h₄]
  · rw [← toLin'_mul, show Tᴴ * T = 1 from ht.1, toLin'_one]

private def shift (d : ℕ) : Square d :=
  Matrix.of fun i j => if i = finRotate d j then 1 else 0

private theorem unitary_shift (d : ℕ) : shift d ∈ unitary (Square d) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  constructor
  · ext i j
    simp [Matrix.mul_apply, shift, Matrix.one_apply]
    split_ifs <;> solve | rfl | grind
  · ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp (finRotate d).symm]
    simp only [shift, Matrix.of_apply, conjTranspose_apply, Equiv.apply_symm_apply]
    simp [Matrix.one_apply]

private theorem shift_rank (n : ℕ) (t : ℂ) :
    let U : Square (n+1) := diagonal (fun i => t^i.val)
    (U * shift (n+1) - (t • (1 : Square (n+1))) * shift (n+1) * U).rank ≤ 1 := by
  intro U
  let w := fun i : Fin (n+1) =>
    (U * shift (n+1) - (t • (1 : Square (n+1))) * shift (n+1) * U) i (Fin.last n)
  let v := fun j : Fin (n+1) => if j = Fin.last n then (1 : ℂ) else 0
  refine le_trans (le_of_eq (congrArg Matrix.rank ?_)) (rank_vecMulVec_le w v)
  ext i j
  by_cases hj : j = Fin.last n
  · subst j
    simp [vecMulVec_apply, w, v]
  · have hlt : j.val < n := by
      have hne : j.val ≠ n := fun h => hj (Fin.ext h)
      omega
    have he : (finRotate (n+1) j).val = j.val + 1 := by
      rw [show finRotate (n+1) j = _ from finRotate_of_lt hlt]
    simp only [U, Matrix.smul_mul, one_mul, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, v, ite_eq_right hj, mul_zero, shift, of_apply]
    split
    · next hi => rw [hi, he, pow_succ]; ring
    · ring

/-- A geometric diagonal and a cyclic shift commute up to the prescribed
phase in every column except possibly the last. This includes dimension one. -/
theorem twist_witness (hd : 0 < d) : 1 ∈ twistCosts d := by
  obtain _ | n := d
  · omega
  let t := phaseAt (3 / 8)
  let T : Square (n+1) := t • 1
  let U : Square (n+1) := diagonal (fun i => t^i.val)
  let V := shift (n+1)
  have ht : star t * t = 1 := phase_unit (by constructor <;> norm_num)
  have hr : (2 : ℂ) * (t + star t) = 1 := by
    have h := phase_defect (3/8)
    push_cast at h
    unfold t
    linear_combination -8 * h
  have hT : T ∈ unitary (Square (n+1)) := by
    rw [show T = diagonal (fun _ => t) by
      rw [show T = t • (1 : Square (n+1)) from rfl, ← diagonal_one, ← diagonal_smul]
      congr 1
      funext i
      simp]
    exact scalar_unitary fun _ => ht
  have hU : U ∈ unitary (Square (n+1)) := by
    apply scalar_unitary
    intro i
    rw [star_pow, ← mul_pow, ht, one_pow]
  have hV := unitary_shift (n+1)
  refine ⟨T, U, V, hT, hU, hV, le_antisymm ?_ (twist_lower hd hT hU hV)⟩
  have h₁ : (2 : ℂ) • (T + Tᴴ) = 1 := by
    rw [show T = t • (1 : Square (n+1)) from rfl, conjTranspose_smul, conjTranspose_one,
      ← add_smul, smul_smul, hr, one_smul]
  have comm (A : Square (n+1)) : A * T = T * A := by
    rw [show T = t • (1 : Square (n+1)) from rfl, Matrix.mul_smul,
      Matrix.smul_mul, one_mul, mul_one]
  rw [twistCost, h₁, comm U, comm V, sub_self, sub_self, sub_self, rank_zero, zero_add, zero_add,
    zero_add]
  exact shift_rank n t

end Twist

/-! ## Exact cost of the four rational expressions at every positive order -/

section TwistProgram

open BoundaryDomains BoundaryDomains.Program Matrix Filter
open scoped Matrix

theorem twist_charge {d : ℕ} (X : Table (Fin 3) d) :
    numerator twistProgram 0 X = twistCost (X 0) (X 1) (X 2) := by
  rw [numerator, Fin.sum_univ_four]
  simp [twistProgram, eval_difference, eval, badCount_at_zero, twistCost]

theorem twist_charges (d : ℕ) :
    charges .complex twistProgram d 0 = twistCosts d := by
  ext k
  constructor
  · rintro ⟨X,hX,h⟩
    rw [twist_charge] at h
    exact ⟨_, _, _, (hX 0).1, (hX 1).1, (hX 2).1, h⟩
  · rintro ⟨T,U,V,ht,hu,hv,h⟩
    refine ⟨![T,U,V], ?_, ?_⟩
    · intro i
      refine ⟨?_, fun _ _ => trivial⟩
      fin_cases i
      · exact ht
      · exact hu
      · exact hv
    · rw [twist_charge]
      exact h

theorem twist_minimum {d : ℕ} (hd : 0 < d) : IsLeast (twistCosts d) 1 := by
  refine ⟨twist_witness hd, ?_⟩
  rintro _ ⟨_,_,_,ht,hu,hv,rfl⟩
  exact twist_lower hd ht hu hv

theorem twist_price {d : ℕ} (hd : 0 < d) :
    price .complex twistProgram d 0 = 1 / (d : ℝ) := by
  rw [price, twist_charges, (twist_minimum hd).csInf_eq, Nat.cast_one]

theorem twist_best : best .complex twistProgram 0 = 0 := by
  apply best_of_rate (k := 1) Nat.one_pos
  · exact fun _ _ => price_nonneg _ _ _ _
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    rw [one_mul, twist_price hd, zero_add]

end TwistProgram

/-! ## A quadratic separation bound and Pell approximants on every scale -/

section Pell

private theorem sqrt_bounds : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  constructor <;> nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The gap between √2 m and any smaller integer is at least 1/(4m). -/
theorem sqrt_separation {m : ℕ} (hm : 0 < m) (p : ℤ)
    (hp : (p : ℝ) < Real.sqrt 2 * m) :
    1 ≤ 4 * (m : ℝ) * (Real.sqrt 2 * m - p) := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) m) sqrt_bounds.1
  by_cases h : 0 ≤ (p : ℝ)
  · have he : (Real.sqrt 2 * m)^2 = 2 * (m : ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hs := pow_lt_pow_left₀ hp h (by decide : (2 : ℕ) ≠ 0)
    rw [he] at hs
    have hi : p^2 < 2 * (m : ℤ)^2 := by exact_mod_cast hs
    have hl : (p : ℝ)^2 + 1 ≤ 2 * (m : ℝ)^2 := by
      exact_mod_cast (show p^2 + 1 ≤ 2 * (m : ℤ)^2 by omega)
    have hu : Real.sqrt 2 * m + p ≤ 4 * (m : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right sqrt_bounds.2.le (Nat.cast_nonneg (α := ℝ) m)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hp.le))
    nlinarith only [he, hl]
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

/-- At a quadratic packing endpoint, any admissible integer total rank
loses at least 1/(16m). -/
theorem quadratic_separation {Q r m : ℕ} (hm : 0 < m)
    (hr : (r : ℝ) ≤ (Q - lambda) * m) :
    1 ≤ 16 * (m : ℝ) * ((Q - lambda) * m - r) := by
  have hi := (lambda_irrational.natCast_sub Q).mul_natCast hm.ne'
  have ht := hr.lt_of_ne (hi.ne_nat r).symm
  let p : ℤ := 4 * (r : ℤ) - (4 * Q - 10) * m
  have eq : Real.sqrt 2 * m - p = 4 * ((Q - lambda) * m - r) := by
    unfold p lambda
    push_cast
    ring
  have hs := sqrt_separation hm p (sub_pos.mp (eq.symm ▸
    mul_pos (by norm_num : (0 : ℝ) < 4) (sub_pos.mpr ht)))
  rw [eq] at hs
  linarith

/-- Successive solutions of p² + 1 = 2q² grow by a bounded factor.
The loose factor seven keeps the induction over natural numbers. -/
theorem pell_window (N : ℕ) (hN : 0 < N) :
    ∃ p q : ℕ, N ≤ q ∧ q ≤ 7*N ∧ p^2 + 1 = 2*q^2 := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨1,1,by decide,by decide,by decide⟩
  | succ N hN ih =>
    obtain ⟨p,q,hq,hu,he⟩ := ih
    by_cases h : N + 1 ≤ q
    · exact ⟨p,q,h,by omega,he⟩
    have hp : p ≤ 2*q := by nlinarith
    refine ⟨3*p+4*q, 2*p+3*q, by omega, by omega, ?_⟩
    nlinarith only [he]

/-- A ceiling loss of at most 1/q at d = 4q, for some q on each scale. -/
theorem ceiling_window (N : ℕ) (hN : 0 < N) :
    ∃ p q : ℕ, 0 < p ∧ N ≤ q ∧ q ≤ 7*N ∧ p^2 + 1 = 2*q^2 ∧
      (q : ℝ) * (⌈lambda * (↑(4*q : ℕ) : ℝ)⌉₊ - lambda * (↑(4*q : ℕ) : ℝ)) ≤ 1 := by
  obtain ⟨p,q,hq,hu,he⟩ := pell_window N hN
  have hp₀ : 0 < p := by
    by_contra! hp
    rw [show p = 0 by omega] at he
    norm_num at he
    omega
  refine ⟨p,q,hp₀,hq,hu,he,?_⟩
  have hpr : (p : ℝ)^2 + 1 = 2*(q : ℝ)^2 := by exact_mod_cast he
  have hs : (Real.sqrt 2 * q)^2 = 2*(q : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hl : (p : ℝ) ≤ Real.sqrt 2 * q := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg (α := ℝ) q)]
  have hp : p ≤ 10*q := by nlinarith
  have hc : ⌈lambda * (↑(4*q : ℕ) : ℝ)⌉₊ ≤ 10*q - p := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hp]
    unfold lambda
    push_cast
    linarith
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_sub hp] at hc'
  have hm : (q : ℝ) ≤ Real.sqrt 2 * q + p :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) sqrt_bounds.1).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ha := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hl)
  calc
    _ ≤ (q : ℝ) * (Real.sqrt 2 * q - p) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold lambda at hc' ⊢
      push_cast at hc' ⊢
      linarith
    _ ≤ 1 := by nlinarith only [ha, hpr, hs]

end Pell

/-! ## Disjoint unions and padding by complete graphs -/

section Union

open BoundaryDomains Module
open scoped InnerProductSpace

variable {V W : Type} [Fintype V] [Fintype W]

/-- The two optimizers can use the same ambient space. -/
theorem packingRank_union (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    packingRank (G ⊕g H) m = packingRank G m + packingRank H m := by
  apply le_antisymm
  · obtain ⟨P,hP,he⟩ := peakRank_attained .complex (G ⊕g H).Adj m le_rfl
    obtain ⟨hl,hr⟩ := Clip.split_fits hP
    rw [packingRank, ← he, totalRank, Fintype.sum_sum_type]
    exact add_le_add hl.le_peakRank hr.le_peakRank
  · obtain ⟨P,hP,he⟩ := peakRank_attained .complex G.Adj m le_rfl
    obtain ⟨Q,hQ,hf⟩ := peakRank_attained .complex H.Adj m le_rfl
    have h := (Clip.merge_fits hP hQ).le_peakRank
    unfold packingRank
    rw [← he, ← hf]
    simpa only [totalRank, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h

theorem packingNumber_union (G : SimpleGraph V) (H : SimpleGraph W) :
    packingNumber (G ⊕g H) = packingNumber G + packingNumber H :=
  Clip.strict_add .complex G H

theorem packingRank_complete [Nonempty V] (m : ℕ) :
    packingRank (⊤ : SimpleGraph V) m = m := by
  refine le_antisymm ?_ (dim_le_packingRank _ _)
  obtain ⟨U,hU,hu⟩ := (le_packingRank_iff (G := (⊤ : SimpleGraph V)) (d := m)).mp le_rfl
  have h : Pairwise fun i j => U i ⟂ U j := fun _ _ hij => hU hij
  rw [← dim_iSup_ortho h] at hu
  exact hu.trans ((Submodule.finrank_le _).trans_eq (dim_space m))

/-- Q disjoint copies of the eleven-vertex complete graph attain Q at every order. -/
theorem clique_padding (Q : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (C : SimpleGraph V), Fintype.card V = 11 * Q ∧
      packingNumber C = Q ∧ ∀ m : ℕ, packingRank C m = Q * m := by
  have clique : packingNumber (⊤ : SimpleGraph (Fin 11)) = 1 := by
    apply le_antisymm _ (one_le_packingNumber _)
    apply packingNumber_le
    intro m hm
    rw [packingRank_complete, div_self (by positivity)]
  induction Q with
  | zero =>
    let C : SimpleGraph Empty := ⊥
    have he (m : ℕ) : packingRank C m = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using packingRank_le C m)
    refine ⟨Empty,inferInstance,C,by simp,?_,by simp [he]⟩
    apply le_antisymm
    · simpa using packingNumber_le_card C
    · simpa [he] using packingRatio_le C Nat.one_pos
  | succ Q ih =>
    obtain ⟨V,_,C,hn,hp,he⟩ := ih
    refine ⟨V ⊕ Fin 11,inferInstance,C ⊕g (⊤ : SimpleGraph (Fin 11)),?_,?_,?_⟩
    · simp [hn, Nat.mul_succ]
    · rw [packingNumber_union, hp, clique, Nat.cast_succ]
    · intro m
      rw [packingRank_union, he, packingRank_complete, Nat.succ_mul]

end Union

/-! ## Degrees of radicals and rational transformations of a real parameter -/

section Degree

open Polynomial IntermediateField

/-- Eisenstein at 2, followed by Gauss's lemma. -/
theorem irreducible_radical {k : ℕ} (hk : 0 < k) :
    Irreducible (X^k - C (2 : ℚ)) := by
  let P := Ideal.span ({2} : Set ℤ)
  have hp : P.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    Int.prime_two
  have hm := monic_X_pow_sub_C (2 : ℤ) hk.ne'
  have he : (X^k - C (2 : ℤ)).IsEisensteinAt P := by
    apply hm.isEisensteinAt_of_mem_of_notMem hp.ne_top
    · intro n hn
      rw [natDegree_X_pow_sub_C] at hn
      rw [coeff_sub, coeff_X_pow, ite_eq_right hn.ne, coeff_C, Ideal.mem_span_singleton]
      split <;> norm_num
    · rw [coeff_sub, coeff_X_pow, ite_eq_right hk.ne, coeff_C_zero, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      norm_num
  have hi := he.irreducible hp hm.isPrimitive (by rwa [natDegree_X_pow_sub_C])
  have hq := (hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat] at hq
  exact hq

theorem radical_degree {k : ℕ} (hk : 0 < k) :
    let x := (2 : ℝ) ^ (k : ℝ)⁻¹
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree = k := by
  intro x
  have hx : x^k = 2 := Real.rpow_inv_natCast_pow (by norm_num) hk.ne'
  have h : aeval x (X^k - C (2 : ℚ)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hx]
    norm_num
  have hm := monic_X_pow_sub_C (2 : ℚ) hk.ne'
  refine ⟨⟨_,hm.ne_zero,h⟩,?_⟩
  rw [← minpoly.eq_of_irreducible_of_monic (irreducible_radical hk) h hm,
    natDegree_X_pow_sub_C]

/-- A rational change of origin and inversion preserve the generated field. -/
theorem endpoint_field (n Q : ℕ) (x : ℝ) :
    ℚ⟮(n : ℝ) + ((Q : ℝ) - x)⁻¹⟯ = ℚ⟮x⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact add_mem (IntermediateField.natCast_mem _ _) (inv_mem (sub_mem (IntermediateField.natCast_mem _ _)
      (mem_adjoin_simple_self ℚ x)))
  · let y := (n : ℝ) + ((Q : ℝ) - x)⁻¹
    have he : (Q : ℝ) - (y - n)⁻¹ = x := by
      unfold y
      rw [add_sub_cancel_left, inv_inv, sub_sub_cancel]
    change x ∈ ℚ⟮y⟯
    rw [← he]
    exact sub_mem (IntermediateField.natCast_mem _ Q) (inv_mem
      (sub_mem (mem_adjoin_simple_self ℚ y) (IntermediateField.natCast_mem _ n)))

theorem degree_of_field_eq {x y : ℝ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (h : ℚ⟮x⟯ = ℚ⟮y⟯) : (minpoly ℚ x).natDegree = (minpoly ℚ y).natDegree := by
  rw [← adjoin.finrank hx.isIntegral, ← adjoin.finrank hy.isIntegral, h]

theorem irrational_of_degree {x : ℝ} (hx : IsAlgebraic ℚ x)
    (hk : 1 < (minpoly ℚ x).natDegree) : Irrational x := by
  rintro ⟨r,hr⟩
  rw [← adjoin.finrank hx.isIntegral] at hk
  exact hk.ne' (finrank_adjoin_simple_eq_one_iff.mpr (IntermediateField.mem_bot.mpr ⟨r,hr⟩))

end Degree

end PackingToRank
