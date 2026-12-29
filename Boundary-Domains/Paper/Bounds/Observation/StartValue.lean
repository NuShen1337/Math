import Paper.Bounds.Observation.PositiveStart
import Paper.Foundations.Resources.Stability

/-! # The two optimizations can both use starts of full span -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

theorem trial_of_table (hp : Fits .complex E 0 P) (hd : 0 < d) (hs : 0 < score P) :
    ∃ v : Trial E, v.order ≤ d ∧ score P ≤ score v.initial := by
  obtain ⟨Q,hq,he⟩ := global_path hp.proj
  let u : Run E := ⟨d,P,Q,hd,rank_of_positive_score hs,hp,hq,fun t ht i => (he t ht i).1,
    fun t ht i => (he t ht i).2⟩
  obtain ⟨v,hv,_,h,_⟩ := span_run u
  exact ⟨v,hv,h⟩

theorem trial_cap [Nonempty V] (hL : ∀ v, ¬E v v) (hd : 0 < d) :
    ∃ v : Trial E, v.order ≤ d ∧ score v.initial = capped .complex E d 0 := by
  have hn : (Finset.Icc 1 d).Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hd⟩⟩
  obtain ⟨m,hm,he⟩ := Finset.exists_max_image (Finset.Icc 1 d)
    (fun m => optimum .complex E m 0) hn
  obtain ⟨hm',hmd⟩ := Finset.mem_Icc.mp hm
  obtain ⟨P,hp,hg,hs⟩ := positive_optimizer .complex hL hm' (le_refl 0)
  obtain ⟨v,hv,ht⟩ := trial_of_table hp hm' hs
  refine ⟨v,hv.trans hmd,le_antisymm (v.fits.le_optimum.trans
    (optimum_le_capped _ _ le_rfl v.order_pos (hv.trans hmd))) ?_⟩
  apply capped_le hd
  exact fun k hk hkd => (he k (Finset.mem_Icc.mpr ⟨hk,hkd⟩)).trans (hg.ge.trans ht)

theorem unadjusted_eq [Nonempty V] (hL : ∀ v, ¬E v v) (ht : 0 ≤ T) :
    unadjusted E T = best E T := by
  obtain ⟨v,_,_⟩ := trial_cap hL one_pos
  refine le_antisymm (csSup_le ⟨_,v,rfl⟩ ?_) (csSup_le ⟨_,v.toRun,rfl⟩ ?_)
  · rintro _ ⟨u,rfl⟩
    exact u.toRun.le_best ht
  rintro _ ⟨u,rfl⟩
  obtain ⟨w,_,_,_,hw⟩ := span_run u
  refine le_csSup ⟨Fintype.card V,?_⟩ ⟨w,hw T ht⟩
  rintro _ ⟨y,rfl⟩
  exact (y.toRun.bounds ht).2

end BoundaryDomains.Bounds.Budget
