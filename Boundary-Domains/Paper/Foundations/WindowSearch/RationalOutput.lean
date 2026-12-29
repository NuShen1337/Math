import Theoretical.Foundations.WindowSearch.MarginCode
import Paper.Foundations.FiniteTestSteps.InputVerifier
import Paper.Foundations.FiniteTestRational.ArraySearch
import Theoretical.Foundations.Coefficients.Density

/-! # A terminating rational output procedure under a strict inner margin -/

noncomputable section
namespace BoundaryDomains.Effective

open FiniteTest
open scoped Classical

theorem margin_certificate (T : Graph) {p q : ℕ} {t : ℚ} (hq : 0 < q)
    {y : ℝ} (hy : 0 ≤ y) (hw : y < (p:ℝ)/q) (hs : (t:ℝ) < T.B y) :
    ∃ a, marginTest ((T,p,q,t),a) := by
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn hs
  obtain ⟨d,hd⟩ := witness_below_envelope hy hu'
  obtain ⟨hd',b,hb,r,_,s,_,hi⟩ :=
    (unbounded_search true T hq).mp (hd.realify.rational_of_real hw)
  exact ⟨(d+d,u,b,r,s),hd',hb,Rat.cast_lt.mp hu,hi⟩

theorem margin_output :
    ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ i (T : Graph) (p q : ℕ) (t : ℚ),
      read i = (T,p,q,t) → 0 < q →
      (∀ y, 0 ≤ y → y < (p:ℝ)/q → (t:ℝ) < T.B y → (f i).Dom) ∧
      ∀ j ∈ f i, let a : MarginAnswer := read j
        0 < a.1 ∧ 0 < a.2.2.1 ∧ Fits .rational T.G.Adj ((p:ℝ)/q) (marginTable T a) ∧
          (t:ℝ) < score (marginTable T a) := by
  obtain ⟨f,hf,hr⟩ := margin_test_run.partial_select
  refine ⟨f,hf,?_⟩
  intro i T p q t hi hq
  obtain ⟨hdom,hout⟩ := hr i
  rw [hi] at hdom hout
  refine ⟨fun _ hy hw hs => hdom.mpr (margin_certificate T hq hy hw hs),?_⟩
  intro j hj
  have ok := hout j hj
  generalize (read j : MarginAnswer) = a at ok ⊢
  obtain ⟨d,u,b,r,s⟩ := a
  obtain ⟨hd,hb,ht,hv⟩ := ok
  obtain ⟨hp,hs⟩ := ((input_verifier true).2 T d b p q r s u hd hb hq).mp hv
  exact ⟨hd,hb,hp,(Rat.cast_lt.mpr ht).trans_le hs⟩

end BoundaryDomains.Effective
