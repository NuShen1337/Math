import Theoretical.Foundations.RefineOffset.ReaderCompiler
import Paper.Foundations.Correction.CorrectedValues

/-! # An effective rational correction with an exact rational table -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

theorem reader_endpoints {s : ℕ} (hs : 1 ≤ s) :
    let L := readerGraph (4*s-1) 102848
    let C := Correction.cap (4*s-1) 102848
    0 < C ∧ (∀ F : Coeff, strict F L.G.Adj = (C:ℝ)-1/s ∧
      soft F L.G.Adj = (C:ℝ)-1/s) ∧
    ∃ P : Table (Fin L.n) (4*s), Fits .rational L.G.Adj 0 P ∧ score P = (C:ℝ)-1/s := by
  let k := 4*s-1
  have hk : k+1 = 4*s := by unfold k; omega
  have h : 4 ≤ k+1 := by omega
  have he : 4 / ((k:ℝ)+1) = 1 / (s:ℝ) := by
    have ht := congrArg (Nat.cast : ℕ → ℝ) hk
    push_cast at ht
    rw [ht]
    field_simp
  refine ⟨by unfold Correction.cap; positivity,fun F => ?_,?_⟩
  · obtain ⟨h₁,h₂,_⟩ := Correction.corrected_values F h (n:=102848) le_rfl
    rw [he] at h₁ h₂
    unfold readerGraph
    rw [label_strict,label_soft]
    exact ⟨h₁,h₂⟩
  · have hw := (Correction.corrected_values .rational h (n:=102848) le_rfl).2.2
    rw [hk,he] at hw
    change ((Correction.cap k 102848:ℝ)-1/s) ∈
      scores .rational (readerGraph k 102848).G.Adj (4*s) 0
    rw [readerGraph,label_scores]
    exact hw

theorem uniform_correction :
    ∃ (L : ℕ → Graph) (C : ℕ → ℕ), Run Zero L ∧ Run Zero C ∧
      ∀ s : ℕ, 1 ≤ s → 0 < C s ∧
        (∀ F : Coeff, strict F (L s).G.Adj = (C s:ℝ)-1/s ∧
          soft F (L s).G.Adj = (C s:ℝ)-1/s) ∧
        ∃ P : Table (Fin (L s).n) (4*s), Fits .rational (L s).G.Adj 0 P ∧
          score P = (C s:ℝ)-1/s := by
  have hk : Run Zero (fun s : ℕ => 4*s-1) :=
    ((Run.const 4).nmul Run.id).nsub (.const 1)
  exact ⟨_,_,hk.reader 102848,hk.reader_cap 102848,fun _ hs => reader_endpoints hs⟩

end BoundaryDomains.Effective
