import Statement.Bounds.Spectra.LossData
import Paper.Inverse.Realization.WindowFees
import Paper.Foundations.Resources.Queries
import Theoretical.Foundations.Costs.OptimalCut

/-! # Bounds on finite profiles and the limiting score–price region -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

theorem price_eq (E : V → V → Prop) (P : Table V d) :
    price E P = (violations E P 0:ℝ)/d := by
  rw [price,edges,← Finset.sum_div,Finset.sum_filter,Fintype.sum_prod_type,
    Finset.sum_comm,violations]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,badCount_at_zero]

theorem price_bounds (E : V → V → Prop) (P : Table V d) (hd : 0 < d) :
    price E P ∈ Set.Icc (0:ℝ) ((edges E).card:ℝ) := by
  refine ⟨by rw [price_eq]; positivity,?_⟩
  unfold price
  have h (e : V × V) : ((P e.1 * P e.2).rank:ℝ)/d ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ) < d)).mpr
    exact Nat.cast_le.mpr (by simpa using (P e.1 * P e.2).rank_le_card_width)
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

theorem zero_price (h : Fits .complex E 0 P) : price E P = 0 := by
  rw [price_eq,violations_zero h,Nat.cast_zero,zero_div]

theorem price_correction (E : V → V → Prop) (hd : 0 < d) (hp : ∀ v, IsProjection (P v)) :
    score P - price E P ≤ strict .complex E := by
  rw [price_eq]
  exact ((spectral_penalty E d le_rfl).2 ⟨P,hp,rfl⟩).trans
    (optimum_le_envelope _ _ hd le_rfl)

theorem region_iff {x : ℝ × ℝ} : x ∈ region E ↔
    ∃ (a : ℕ → ℕ) (Y : ∀ j, Table V (a j)), (∀ j, 0 < a j) ∧
      (∀ j v, IsProjection (Y j v)) ∧
      Tendsto (fun j => score (Y j)) atTop (𝓝 x.1) ∧
      Tendsto (fun j => price E (Y j)) atTop (𝓝 x.2) ∧
      Tendsto (fun j => traceError E (Y j)) atTop (𝓝 0) := by
  change (x,0) ∈ closure (finiteProfiles E) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨f,hf,ht⟩
    choose a ha Y hp he using fun j => (show ∃ (d : ℕ) (_ : 0 < d) (P : Table V d),
      (∀ v, IsProjection (P v)) ∧ sample E P = f j from hf j)
    have hu : Tendsto (fun j => sample E (Y j)) atTop (𝓝 (x,0)) := ht.congr fun j => (he j).symm
    exact ⟨a,Y,ha,hp,hu.fst_nhds.fst_nhds,hu.fst_nhds.snd_nhds,hu.snd_nhds⟩
  · rintro ⟨a,Y,ha,hp,hs,hb,hh⟩
    exact ⟨_,fun n => ⟨a n,ha n,Y n,hp n,rfl⟩,(hs.prodMk_nhds hb).prodMk_nhds hh⟩

theorem region_le {x : ℝ × ℝ} (hx : x ∈ region E) :
    x.1 ≤ soft .complex E ∧ x.1 - x.2 ≤ strict .complex E := by
  obtain ⟨a,Y,ha,hp,hs,hb,hh⟩ := region_iff.mp hx
  refine ⟨le_soft fun z hz => ?_,le_of_tendsto (hs.sub hb)
    (Eventually.of_forall fun n => price_correction _ (ha n) (hp n))⟩
  have hu := hs.sub (hh.div_const (z^2))
  rw [zero_div,sub_zero] at hu
  apply le_of_tendsto hu
  exact Eventually.of_forall fun n => by
    obtain ⟨_,ht,he⟩ := trace_to_window E (Y n) (hp n) hz
    exact he.trans (ht.le_envelope (ha n))

theorem region_closed (E : V → V → Prop) : IsClosed (region E) := by
  exact isClosed_closure.preimage (show Continuous (fun x : ℝ × ℝ => (x,(0:ℝ))) by fun_prop)

theorem region_box {x : ℝ × ℝ} (hx : x ∈ region E) :
    x ∈ Set.Icc (0:ℝ) (Fintype.card V:ℝ) ×ˢ Set.Icc (0:ℝ) ((edges E).card:ℝ) := by
  obtain ⟨a,Y,ha,_,hs,hb,_⟩ := region_iff.mp hx
  exact ⟨isClosed_Icc.mem_of_tendsto hs (Eventually.of_forall fun n =>
      ⟨score_nonneg _,score_le _⟩),
    isClosed_Icc.mem_of_tendsto hb (Eventually.of_forall fun n => price_bounds _ _ (ha n))⟩

theorem region_compact (E : V → V → Prop) : IsCompact (region E) := by
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (region_closed E)
    (fun _ hx => region_box hx)

end BoundaryDomains.Bounds.Loss
