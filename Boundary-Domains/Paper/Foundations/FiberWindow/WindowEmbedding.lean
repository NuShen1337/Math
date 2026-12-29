import Theoretical.Foundations.FiberWindow.UnitIndependence
import Paper.Foundations.Alternation.GraphEmbedding

/-! # The projected and approximate readings of the same signed system -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

theorem window_embedding (X : SimpleGraph (Fin n)) :
    ∃ (f : Xᶜ →g (encoded X)ᶜ) (π : (encoded X)ᶜ →g Xᶜ),
      Function.LeftInverse π f ∧ (∀ B, B.val.1 = start X (π B)) ∧
      (∀ i, (f i).val = (start X i,stop i)) ∧
      let L := maxFiber π
      (∀ F d z, 0 ≤ z → ((L:ℝ)-1)*z < 1 →
        optimum F X.Adj d z ≤ optimum F (encoded X).Adj d z ∧
        optimum F (encoded X).Adj d z ≤ optimum F X.Adj d ((L:ℝ)*z/(1-((L:ℝ)-1)*z))) ∧
      (∀ F d z, 0 ≤ z → ∀ M : Table (Fin n) d, Fits F X.Adj z M →
        ∃ R : Table (Blocks X) d, Fits F (encoded X).Adj z R ∧
          (∀ i, R (f i) = M i) ∧ (∀ B, B ∉ Set.range f → R B = 0) ∧
          totalRank R = totalRank M) ∧
      ∀ F d z, 0 ≤ z → ((L:ℝ)-1)*z < 1 → ∀ M : Table (Blocks X) d,
        Fits F (encoded X).Adj z M →
          ∃ R : Table (Fin n) d, Fits F X.Adj ((L:ℝ)*z/(1-((L:ℝ)-1)*z)) R ∧
            (∀ i, (R i).rank = ∑ B ∈ fiber π i, (M B).rank) ∧
            (∀ i, ∀ B ∈ fiber π i, R i*M B = M B) ∧ totalRank R = totalRank M := by
  obtain ⟨f,π,hi,hπ,hf⟩ := retract X
  refine ⟨f,π,hi,hπ,hf,fun F d _ hz hs =>
    ⟨section_window_le f hi.injective F d hz,packing_window_le π F d hz (fiber_max π) hs⟩,
    ?_,fun _ _ _ hz hs _ hm => fold_at_window π hm hz (fiber_max π) hs⟩
  intro F d z hz M hm
  have hl (B) : (fiber f B).card ≤ 1 :=
    card_le_one.mpr fun _ hu _ hv => hi.injective ((fiber_eq hu).trans (fiber_eq hv).symm)
  obtain ⟨R,hr,hn,hx,ht⟩ := fold_at_window f hm hz hl (by simp)
  refine ⟨R,by simpa using hr,?_,?_,ht⟩
  · intro i
    have he : fiber f (f i) = {i} := by ext; simp [fiber,hi.injective.eq_iff]
    have ha := hx (f i) i (by simp [he])
    have hc := hn (f i)
    rw [he,sum_singleton] at hc
    have hi' : (M i).mulVecLin.range ≤ (R (f i)).mulVecLin.range := by
      have h := congrArg Matrix.mulVecLin ha
      rw [mulVecLin_mul] at h
      exact h ▸ LinearMap.range_comp_le_range _ _
    have hg := Submodule.eq_of_le_of_finrank_le hi' hc.le
    have hu := (hm.proj i).mul_eq_of_range hg.ge
    exact ((hm.proj i).reverse (hr.proj _) hu).symm.trans ha
  · intro B hb
    have he : fiber f B = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => hb ⟨u,fiber_eq hu⟩
    have hc := hn B
    rw [he,sum_empty] at hc
    rw [Matrix.rank,← Matrix.toLin'_apply',Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot] at hc
    exact toLin'.injective (hc.trans (map_zero _).symm)

theorem signed_endpoints (X : SimpleGraph (Fin n)) (F : Coeff) :
    projectedAlt F (rules n) (output X) = 2*strict F X.Adj ∧
    approximateAlt F (rules n) (output X) = 2*soft F X.Adj := by
  obtain ⟨f,π,_⟩ := retract X
  have hd : delta (output X) = 0 := by rw [delta,(endpoint_bits X).1,(endpoint_bits X).2]; simp
  have hr := le_antisymm (strict_fold_le π F) (strict_fold_le f F)
  have hs := le_antisymm (soft_fold_le π F) (soft_fold_le f F)
  change strict F (conflict (rules n) (output X)).Adj = _ at hr
  change soft F (conflict (rules n) (output X)).Adj = _ at hs
  simp only [projectedAlt,approximateAlt,hd,Nat.cast_zero,add_zero]
  exact ⟨congrArg (fun x : ℝ => 2*x) hr,congrArg (fun x : ℝ => 2*x) hs⟩

end BoundaryDomains.Flips
