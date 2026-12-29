import Theoretical.Foundations.Coefficients.Gram
import Theoretical.Foundations.Coefficients.Realification
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Simultaneous rank-preserving rational approximation -/

noncomputable section
namespace BoundaryDomains

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem rectangular_limit {α β γ : Type} [Fintype β]
    {A : ℕ → Matrix α β ℂ} {B : ℕ → Matrix β γ ℂ} {a : Matrix α β ℂ} {b : Matrix β γ ℂ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun n => A n * B n) atTop (𝓝 (a*b)) := by
  have hc : Continuous (fun q : Matrix α β ℂ × Matrix β γ ℂ => q.1 * q.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hl := (hc.tendsto (a,b)).comp (ha.prodMk_nhds hb)
  exact hl

omit [Fintype ι] [DecidableEq ι] in
private theorem cols_approx (B : Matrix (Fin d) ι ℂ)
    (hb : ∀ i j, (B i j).im = 0) :
    ∃ A : ℕ → Matrix (Fin d) ι ℚ,
      Tendsto (fun n => (A n).map (Rat.castHom ℂ)) atTop (𝓝 B) := by
  choose a _ _ ha using fun i j => Real.exists_seq_rat_strictMono_tendsto (B i j).re
  refine ⟨fun n => Matrix.of (fun i j => a i j n), ?_⟩
  change Tendsto (fun n i j => (a i j n : ℂ)) atTop (𝓝 (fun i j => B i j))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have h : ((B i j).re : ℂ) = B i j := by apply Complex.ext <;> simp [hb]
  have ht := (Complex.continuous_ofReal.tendsto _).comp (ha i j)
  simpa only [Function.comp_def, Complex.ofReal_ratCast, h] using ht

private theorem projection_limit {B : Matrix (Fin d) ι ℂ}
    (h : IsUnit (Bᴴ * B).det) {A : ℕ → Matrix (Fin d) ι ℂ}
    (ha : Tendsto A atTop (𝓝 B)) :
    Tendsto (fun n => columnProjection (A n)) atTop (𝓝 (columnProjection B)) ∧
    ∀ᶠ n in atTop, IsUnit ((A n)ᴴ * A n).det := by
  have hat : Tendsto (fun n => (A n)ᴴ) atTop (𝓝 Bᴴ) :=
    (continuous_id.matrix_conjTranspose.tendsto B).comp ha
  have hg := rectangular_limit hat ha
  have hi : ContinuousAt Ring.inverse (Bᴴ * B).det := by
    simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ h.ne_zero
  have hgi := (continuousAt_matrix_inv _ hi).tendsto.comp hg
  refine ⟨rectangular_limit (rectangular_limit ha hgi) hat, ?_⟩
  have hd := (continuous_id.matrix_det.tendsto _).comp hg
  exact (hd.eventually_ne h.ne_zero).mono fun _ hn => isUnit_iff_ne_zero.mpr hn

/-- The zero-rank case uses the empty independent set of columns. -/
theorem rational_projection {P : Square d} (hp : IsProjection P)
    (hc : ∀ i j, (P i j).im = 0) :
    ∃ Q : ℕ → Square d, Tendsto Q atTop (𝓝 P) ∧
      ∀ᶠ n in atTop, IsProjection (Q n) ∧ (Q n).rank = P.rank ∧
        ∀ i j, Coeff.rational.admits (Q n i j) := by
  classical
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' ℂ P.col
  let : Fintype κ := Fintype.ofInjective a ha
  let B := P.submatrix id a
  have hu := gram_unit B hli
  have hr : B.mulVecLin.range = P.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact hsp
  have hP := projection_from_cols hp B hu hr
  obtain ⟨A, hA⟩ := cols_approx B (fun i j => hc i (a j))
  obtain ⟨hl, hgood⟩ := projection_limit hu hA
  rw [hP] at hl
  refine ⟨_, hl, ?_⟩
  filter_upwards [hgood] with n hn
  refine ⟨columnProjection_proj _ hn, ?_, columnProjection_rational (A n)⟩
  rw [columnProjection_rank _ hn, ← hP, columnProjection_rank B hu]

variable {V : Type*} [Fintype V] {E : V → V → Prop} {z w τ : ℝ}

/-- A single choice of approximation index controls all the edges. -/
theorem rational_table {P : Table V d} (hp : Fits .real E z P) (hw : z < w) :
    ∃ Q : Table V d, Fits .rational E w Q ∧ ∀ v, (Q v).rank = (P v).rank := by
  choose Q hlim hgood using fun v => rational_projection (hp.proj v) (hp.coeff v)
  have he : ∀ᶠ n in atTop, ∀ u v, E u v → ‖Q u n * Q v n‖ ≤ w := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases e : E u v
    · have h := ((hlim u).mul (hlim v)).norm
      exact (h.eventually (gt_mem_nhds ((hp.edge u v e).trans_lt hw))).mono
        fun _ hn _ => le_of_lt hn
    · exact Eventually.of_forall fun _ huv => (e huv).elim
  obtain ⟨n,hv,he'⟩ := ((eventually_all.mpr hgood).and he).exists
  exact ⟨fun v => Q v n, ⟨fun v => (hv v).1, fun v => (hv v).2.2, he'⟩,
    fun v => (hv v).2.1⟩

theorem real_to_rational {P : Table V d} (hp : Fits .real E z P) (hw : z < w) :
    ∃ Q : Table V d, Fits .rational E w Q ∧ score Q = score P := by
  obtain ⟨Q,hq,hr⟩ := rational_table hp hw
  exact ⟨Q,hq,by simp only [score,totalRank,hr]⟩

theorem Reaches.rational_of_real (h : Reaches .real E z τ d) (hw : z < w) :
    Reaches .rational E w τ d := by
  obtain ⟨hd,P,hp,ht⟩ := h
  obtain ⟨Q,hq,hs⟩ := real_to_rational hp hw
  exact ⟨hd,Q,hq,hs.symm ▸ ht⟩

theorem complex_to_rational_window (E : V → V → Prop) (hz : 0 ≤ z) (hw : z < w) :
    envelope .complex E z ≤ envelope .rational E w := by
  rw [← real_eq_complex E hz]
  refine envelope_le hz fun _ hd _ hp => ?_
  obtain ⟨Q,hq,he⟩ := real_to_rational hp hw
  exact he.symm.le.trans (hq.le_envelope hd)

/-- All four soft endpoints agree. The proof uses positive slack and never
rounds a strict table at zero slack. -/
theorem soft_invariant (F : Coeff) (E : V → V → Prop) :
    soft F E = soft .complex E := by
  apply le_antisymm
  · refine le_soft fun w hw => (soft_le_envelope F E hw).trans ?_
    exact envelope_le hw.le fun _ hd _ hp =>
      (hp.extend (H := .complex) (fun _ _ => trivial)).le_envelope hd
  · refine le_soft fun w hw => ?_
    have h := soft_le_envelope .complex E (half_pos hw)
    have h' := complex_to_rational_window E (half_pos hw).le (half_lt_self hw)
    apply (h.trans h').trans
    cases F with
    | rational => exact le_rfl
    | gaussian => exact (rational_eq_gaussian E hw.le).le
    | real =>
      refine envelope_le hw.le fun _ hd _ hp => (hp.extend (H := .real) ?_).le_envelope hd
      rintro _ ⟨q,rfl⟩
      simp [Coeff.admits]
    | complex =>
      exact envelope_le hw.le fun _ hd _ hp =>
        (hp.extend (H := .complex) (fun _ _ => trivial)).le_envelope hd

end BoundaryDomains
