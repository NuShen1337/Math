import Paper.Inverse.Limits.SupportMass

/-! # Attainment of the support minimum on matrix representatives

The minimizing tuple works for every free ultrafilter at once. Minimality
is tested against arbitrary bounded sequences along the chosen filter.
-/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {V J : Type*} {d : ℕ} {z t : ℝ} {A P Q R : Square d}

variable [Fintype J] {L : J → Expr V} {ω : Filter ℕ}
  {X : ∀ n, Table V n} {Y : ∀ n, J → Square n} {s : ℝ}

theorem support_lower [ω.NeBot] (hω : ω ≤ atTop)
    (hx : ∀ n, Feasible .complex (X n))
    (hp : ∀ n i, IsProjection (Y n i))
    (hA : ∀ i, Tendsto (fun n => hsSquare (eval (X n) (L i)*(1-Y n i))) ω (𝓝 0))
    (hs : Tendsto (fun n => supportMass (Y n)) ω (𝓝 s)) : limiting .complex L ≤ s := by
  apply limiting_le
  intro t ht
  have ha : Tendsto (fun n => ∑ i, hsSquare (eval (X n) (L i)*(1-Y n i))) ω (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hA i)
  have hb := (hs.const_mul (t^2)).add ha
  rw [add_zero] at hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
  apply ge_of_tendsto hb
  filter_upwards [(eventually_gt_atTop 0).filter_mono hω] with n hn
  exact mass_bound L (hx n) (hp n) ht hn

theorem minimal_of_mass (hω : ω ≤ atTop) (hx : ∀ n, Feasible .complex (X n))
    (hp : ∀ n i, IsProjection (Y n i))
    (hA : ∀ i, Tendsto (fun n => hsSquare (eval (X n) (L i)*(1-Y n i))) ω (𝓝 0))
    (hs : Tendsto (fun n => supportMass (Y n)) ω (𝓝 (limiting .complex L))) (j : J) :
    RightSupport ω (fun n => eval (X n) (L j)) (fun n => Y n j) := by
  refine ⟨fun n => hp n j,hA j,?_⟩
  rintro B ⟨c,hc⟩ hB
  have ha : Tendsto (fun n => ∑ i, hsSquare (eval (X n) (L i)*(1-Y n i))) ω (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hA i)
  apply tendsto_order.2
  constructor
  · exact fun _ hu => Eventually.of_forall fun n => hu.trans_le (hs_nonneg _)
  intro ε hε
  have hg : Tendsto (fun t => 2*c^2 * (limiting .complex L - best .complex L t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (((varying_limit .complex L).const_sub (limiting .complex L)).const_mul (2*c^2))
  have hu : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',he⟩ := (hu.and (hg.eventually (gt_mem_nhds hε))).exists
  have hb := ((((hs.const_mul (t^2)).add ha).sub_const (t^2 * best .complex L t)).const_mul
    (2*c^2)).add (hB.const_mul 2)
  have hd : 2*c^2 * (t^2 * limiting .complex L + 0 - t^2 * best .complex L t) +
      2*0 < t^2 * ε := by
    rw [add_zero,← mul_sub,mul_zero,add_zero,mul_left_comm]
    exact mul_lt_mul_of_pos_left he (by positivity)
  filter_upwards [(eventually_gt_atTop 0).filter_mono hω,hb.eventually (gt_mem_nhds hd)]
    with n hn hh
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (annihilator_bound L (hx n) (hp n) ht' hn j (hc n)) hh) (sq_nonneg _)

theorem common_optimizer (L : J → Expr V) :
    ∃ (X : ∀ n, Table V n) (Y : ∀ n, J → Square n),
      (∀ n, Feasible .complex (X n)) ∧
      Tendsto (fun n => supportMass (Y n)) atTop (𝓝 (limiting .complex L)) ∧
      ∀ ω : Filter ℕ, ω ≤ atTop → ∀ i,
        RightSupport ω (fun n => eval (X n) (L i)) (fun n => Y n i) := by
  obtain ⟨X,u,hx,hu,ht,hs⟩ := limiting_sequence .complex L
  choose Y hp he hm using fun n => threshold_mass L (X n) (hu n).le
  have hy : Tendsto (fun n => supportMass (Y n)) atTop (𝓝 (limiting .complex L)) := by
    simp_rw [hm]
    exact hs
  have ha (i : J) : Tendsto (fun n => hsSquare (eval (X n) (L i)*(1-Y n i)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => u n ^ 2) atTop (𝓝 0) := by simpa using ht.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun n => hs_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hs_op hn (he n i)
  exact ⟨X,Y,hx,hy,fun _ hω => minimal_of_mass hω hx hp
    (fun i => (ha i).mono_left hω) (hy.mono_left hω)⟩

theorem support_minimum (L : J → Expr V) [ω.NeBot] (hω : ω ≤ atTop) :
    IsLeast (supportCosts ω L) (limiting .complex L) := by
  constructor
  · obtain ⟨X,Y,hx,ht,hp⟩ := common_optimizer L
    exact ⟨X,Y,hx,hp ω hω,ht.mono_left hω⟩
  · rintro s ⟨X,Y,hx,hp,hs⟩
    exact support_lower hω hx (fun n i => (hp i).projection n)
      (fun i => (hp i).supported) hs

end BoundaryDomains.Program
