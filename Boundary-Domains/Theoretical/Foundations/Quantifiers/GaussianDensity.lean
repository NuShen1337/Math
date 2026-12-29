import Theoretical.Foundations.Quantifiers.GaussianColumns

/-! # Gaussian rounding preserves rank and physical order -/

noncomputable section
namespace BoundaryDomains

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {ι : Type}

theorem gaussian_projection {P : Square d} (hp : IsProjection P) :
    ∃ Q : ℕ → Square d, Tendsto Q atTop (𝓝 P) ∧
      ∀ᶠ n in atTop, IsProjection (Q n) ∧ (Q n).rank = P.rank ∧
        ∀ i j, Coeff.gaussian.admits (Q n i j) := by
  classical
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' ℂ P.col
  let : Fintype κ := Fintype.ofInjective a ha
  let B := P.submatrix id a
  have hu := gram_unit B hli
  have hr : B.mulVecLin.range = P.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact hsp
  have hP := projection_from_cols hp B hu hr
  obtain ⟨A,hA,he⟩ := gaussian_columns B
  obtain ⟨hl,hgood⟩ := column_projection_tendsto hu hA
  rw [hP] at hl
  refine ⟨_,hl,?_⟩
  filter_upwards [hgood] with n hn
  refine ⟨columnProjection_proj _ hn,?_,Coeff.projected (he n)⟩
  rw [columnProjection_rank _ hn,← hP,columnProjection_rank B hu]

variable {V : Type*} [Fintype V] {E : V → V → Prop} {z w τ : ℝ}

theorem gaussian_table {P : Table V d} (hp : Fits .complex E z P) (hw : z < w) :
    ∃ Q : Table V d, Fits .gaussian E w Q ∧ ∀ v, (Q v).rank = (P v).rank := by
  choose Q hlim hgood using fun v => gaussian_projection (hp.proj v)
  have he : ∀ᶠ n in atTop, ∀ u v, E u v → ‖Q u n * Q v n‖ ≤ w := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases e : E u v
    · have h := ((hlim u).mul (hlim v)).norm
      exact (h.eventually (gt_mem_nhds ((hp.edge u v e).trans_lt hw))).mono
        fun _ hn _ => le_of_lt hn
    · exact Eventually.of_forall fun _ huv => (e huv).elim
  obtain ⟨n,hv,he'⟩ := ((eventually_all.mpr hgood).and he).exists
  exact ⟨fun v => Q v n,⟨fun v => (hv v).1,fun v => (hv v).2.2,he'⟩,
    fun v => (hv v).2.1⟩

theorem Reaches.gaussian_of_complex (h : Reaches .complex E z τ d) (hw : z < w) :
    Reaches .gaussian E w τ d := by
  obtain ⟨hd,P,hp,ht⟩ := h
  obtain ⟨Q,hq,hr⟩ := gaussian_table hp hw
  have hs : score Q = score P := by simp only [score,totalRank,hr]
  exact ⟨hd,Q,hq,hs.symm ▸ ht⟩

end BoundaryDomains
