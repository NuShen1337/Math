import Paper.Foundations.GroupProgram.RowCompilation
import Statement.Foundations.GroupGraphs.GraphSpace
import Paper.Foundations.GroupProgram.SmallResiduals
import Paper.Inverse.Recovery.BothDirections
import Paper.Foundations.Packing.JoinUnit

/-! # The same graph across all fields and physical orders -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

theorem full_window {W : Type} [Fintype W] {G : SimpleGraph W} {q : ℝ}
    (cap : ∀ d, 0 < d → ∀ t : ℝ, 0 ≤ t → t ≤ 1/2^27 → optimum .complex G.Adj d t ≤ q)
    (full : ∀ t : ℝ, 0 < t → ∃ d, Reaches .complex G.Adj t q d)
    (F : Coeff) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1/2^27) :
    IsGreatest (spectrum F G.Adj t) q := by
  obtain ⟨d,hd⟩ := full (t/2) (by linarith)
  obtain ⟨hp,P,hP,hs⟩ := (hd.realify.rational_of_real
    (show t/2 < t by linarith)).enlarge_rational F
  have hb : ∀ x ∈ spectrum F G.Adj t, x ≤ q := by
    rintro x ⟨k,hk,X,hx,rfl⟩
    exact (hx.extend (H := .complex) (fun _ _ => trivial)).le_optimum.trans (cap k hk _ ht.le hu)
  exact ⟨⟨_,hp,P,hP,(hb _ ⟨_,hp,P,hP,rfl⟩).antisymm hs⟩,fun _ hx => hb _ hx⟩

theorem soft_value {W : Type} [Fintype W] {G : SimpleGraph W} {q : ℝ}
    (h : ∀ t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum F G.Adj t) q) :
    soft F G.Adj = q := by
  refine le_antisymm ?_ (le_soft fun t ht => ?_)
  · have ht : (0:ℝ) < 1/2^27 := by norm_num
    exact (soft_le_envelope F G.Adj ht).trans_eq (h _ ht le_rfl).csSup_eq
  · have hz := lt_min ht (by norm_num : (0:ℝ) < 1/2^27)
    exact (h _ hz (min_le_right _ _)).csSup_eq.symm.le.trans
      (envelope_mono F G.Adj hz.le (min_le_left _ _))

theorem main_graph (a b : ℕ) :
    ∃ p : Test a b 718 → Row (Register b 718), ∃ H : SimpleGraph (GlobalGraph p),
      Fintype.card (GlobalGraph p) = 11*globalQuota p ∧
      (∀ d, 0 < d → (globalQuota p:ℝ) - optimum .complex H.Adj (11*d) 0 =
        price .complex (mainTests a b) d 0) ∧
      (∀ F t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum F H.Adj t) (globalQuota p:ℝ)) := by
  obtain ⟨p,hp⟩ := main_rows a b
  obtain ⟨H,he,hc,hw⟩ := short_equations p _ hp
  refine ⟨p,H,global_size p,he,full_window hc ?_⟩
  intro t ht
  obtain ⟨d,hd,X,hx,hr⟩ := small_residuals a b ht
  obtain ⟨P,hP,hs⟩ := hw d hd t ht.le X hx fun j => (hr j).le
  exact ⟨11*d,by positivity,P,hP,hs.ge⟩

end BoundaryDomains.RootTable
