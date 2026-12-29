import Theoretical.Inverse.Segments.PathTrack

/-! # A single retained subspace serves every position in a prefix -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

variable {L : Table (Site n) d}

theorem prefix_transport (h : Fits F (chain n).Adj z L) (hz : 0 ≤ z) (hw : z ≤ width n)
    (k : ℕ) (hk : k ≤ n) :
    ∃ P : Square d, IsProjection P ∧ Entries F P ∧ mass L k ≤ P.rank + k*d ∧
      ∀ i : Fin (n+1), i.val ≤ k → ∃ T : Square d, Entries F T ∧
        L (evenSite i)*T = T ∧ ‖T-P‖ ≤ budget k z := by
  induction k with
  | zero =>
    refine ⟨L (port n),h.proj _,h.coeff _,by simp [mass_zero],?_⟩
    intro i hi
    have he : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
    subst i
    exact ⟨_,h.coeff (port n),(h.proj _).idem,by simp [budget]⟩
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    obtain ⟨P,hp,hf,hr,ht⟩ := ih (by omega)
    obtain ⟨T,hT,hA,hE⟩ := ht j.castSucc le_rfl
    obtain ⟨hs,_,hv⟩ := width_bound hz hw
    have hl := h.edge _ _ (odd_edges j).1
    have hu := h.edge _ _ (odd_edges j).2
    obtain ⟨Q,U,hq,hf',hU,hpq,hB,hC,hr'⟩ :=
      step_column (h.proj _) (h.proj _) (h.coeff _) (h.coeff _)
        (hu.trans_lt (by linarith)) hp hf hT
    refine ⟨Q,hq,hf',?_,?_⟩
    · rw [mass_step L j,Nat.succ_mul]
      change mass L k + (L (left j)).rank + (L (right j)).rank ≤ _
      change P.rank + (L (left j)).rank + (L (right j)).rank ≤ _ at hr'
      omega
    intro i hi
    rcases le_or_gt i.val k with he|he
    · obtain ⟨W,hW,hD,hM⟩ := ht i he
      refine ⟨W*Q,hW.mul hf',by rw [← Matrix.mul_assoc,hD],?_⟩
      exact (restricted_change hpq hq W).trans (hM.trans (budget_mono hz (Nat.le_succ k)))
    · have heq : i = j.succ := by ext; simp [j]; omega
      subst i
      rw [budget_step]
      exact ⟨U,hU,hB,travel_step hp hq hpq hB hA hC hl hu hz hs hE
        ((budget_mono hz (show k ≤ n by omega)).trans hv)⟩

theorem chain_read (h : Fits F (chain n).Adj z L) (hz : 0 ≤ z) (hw : z ≤ width n) :
    ∃ P : Square d, IsProjection P ∧ Entries F P ∧ totalRank L ≤ P.rank+n*d ∧
      ∀ i : Fin (n+1), ∃ T : Square d, L (evenSite i)*T = T ∧ ‖T-P‖ ≤ budget n z := by
  obtain ⟨P,hp,hf,hr,ht⟩ := prefix_transport h hz hw n le_rfl
  rw [mass_end] at hr
  refine ⟨P,hp,hf,hr,fun i => ?_⟩
  obtain ⟨T,_,he,hb⟩ := ht i (by omega)
  exact ⟨T,he,hb⟩

end BoundaryDomains.Cubic
