import Theoretical.Inverse.FactorComparison.IsometryTrace
import Theoretical.Inverse.TraceConvergence.RisingLimits
import Theoretical.Inverse.SpectralCuts.CutFunctions

/-! # Approaching the supremum among extensions of each partial isometry -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {P Q V W X Y : R}

theorem FiniteFactor.choose_part (F : FiniteFactor τ)
    (M : Set R) (hp : ∀ x ∈ M, PartialMap x) (n : ℕ) (V : M) :
    ∃ W : M, AgreesOnPart V.val W.val ∧
      ∀ U ∈ M, AgreesOnPart V.val U → squareTwo τ U ≤ squareTwo τ W.val + cutLevel n := by
  let S := {r | ∃ U ∈ M, AgreesOnPart V.val U ∧ squareTwo τ U = r}
  have hne : S.Nonempty := ⟨_,V.val,V.property,AgreesOnPart.self _,rfl⟩
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨U,hu,_,rfl⟩
    exact F.partial_upper (hp U hu)
  obtain ⟨_,⟨W,hw,he,rfl⟩,hl⟩ := exists_lt_of_lt_csSup hne
    (sub_lt_self (sSup S) (cutLevel_pos n))
  refine ⟨⟨W,hw⟩,he,fun U hu ha => ?_⟩
  exact (le_csSup hb (show squareTwo τ U ∈ S from ⟨U,hu,ha,rfl⟩)).trans
    (sub_lt_iff_lt_add.mp hl).le

theorem FiniteFactor.growing_parts (F : FiniteFactor τ) (M : Set R)
    (hz : 0 ∈ M) (hp : ∀ x ∈ M, PartialMap x) :
    ∃ X : ℕ → R, (∀ i, X i ∈ M) ∧ (∀ i j, i ≤ j → AgreesOnPart (X i) (X j)) ∧
      ∀ i, ∀ U ∈ M, AgreesOnPart (X i) U → squareTwo τ U ≤ squareTwo τ (X (i+1)) + cutLevel i := by
  choose f hf using F.choose_part M hp
  let Y : ℕ → M := Nat.rec ⟨0,hz⟩ f
  refine ⟨fun i => (Y i).val,fun i => (Y i).property,?_,fun i => (hf i (Y i)).2⟩
  intro i j h
  induction h with
  | refl => exact .self _
  | @step j _ ih => exact ih.trans (hf j (Y j)).1 (hp _ (Y i).property)

theorem FiniteFactor.limit_extension (F : FiniteFactor τ) {Z : ℕ → R}
    (h : LimitTwo τ Z W) (he : ∀ᶠ n in atTop, AgreesOnPart V (Z n)) : AgreesOnPart V W :=
  ⟨((h.adjoint F).mul_right F V).eq_of_eventually F (he.mono fun _ hi => hi.1),
    (h.mul_right F (star V)).eq_of_eventually F (he.mono fun _ hi => hi.2)⟩

theorem FiniteFactor.maximal_part (F : FiniteFactor τ) (M : Set R)
    (hz : 0 ∈ M) (hp : ∀ x ∈ M, PartialMap x)
    (hc : ∀ (Z : ℕ → R) W, (∀ i, Z i ∈ M) → LimitTwo τ Z W → W ∈ M) :
    ∃ V ∈ M, ∀ W ∈ M, AgreesOnPart V W → W = V := by
  obtain ⟨Z,hm,he,hh⟩ := F.growing_parts M hz hp
  have hb i := F.partial_ball (hp _ (hm i))
  have hq := F.rising_cauchy (X := Z) (fun i => squareTwo τ (Z i))
    (fun i => F.partial_upper (hp _ (hm i))) (fun i j hij => ((he i j hij).increase F).le)
  obtain ⟨A,_,ha⟩ := F.ball_limit hb hq
  have hl (i : ℕ) : AgreesOnPart (Z i) A :=
    F.limit_extension ha ((eventually_ge_atTop i).mono fun j hj => he i j hj)
  refine ⟨A,hc Z A hm ha,fun W hw h => h.eq F ?_⟩
  by_contra! hlt
  obtain ⟨n,hn⟩ := (cutLevel_tendsto.eventually
    (gt_mem_nhds (sub_pos.mpr hlt))).exists
  have hu := hh n W hw ((hl n).trans h (hp _ (hm n)))
  change cutLevel n < squareTwo τ W - squareTwo τ A at hn
  linarith [(hl (n+1)).mono F]

end BoundaryDomains.Tracial
