import Statement.Foundations.EffectiveGraphs.GraphCombinators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Relabelling preserves the complete score sets -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {V W : Type} {n : ℕ} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

theorem iso_scores (e : V ≃ W) (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y))
    (F : Coeff) (d : ℕ) (z : ℝ) : scores F G.Adj d z ⊆ scores F H.Adj d z := by
  rintro t ⟨P,hP,rfl⟩
  refine ⟨fun x => P (e.symm x), ⟨fun x => hP.proj _,fun x => hP.coeff _,?_⟩,?_⟩
  · intro x y h
    apply hP.edge
    apply (he _ _).mpr
    simpa only [Equiv.apply_symm_apply] using h
  · have eq : totalRank (fun x => P (e.symm x)) = totalRank P :=
      e.symm.sum_comp (fun x => (P x).rank)
    rw [score,eq,score]

theorem iso_equal (e : V ≃ W) (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y))
    (F : Coeff) (d : ℕ) (z : ℝ) : scores F G.Adj d z = scores F H.Adj d z := by
  apply Set.Subset.antisymm (iso_scores e he F d z)
  apply iso_scores e.symm
  intro x y
  simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm

theorem label_scores (G : SimpleGraph V) (e : V ≃ Fin n) (F : Coeff) (d : ℕ) (z : ℝ) :
    scores F (label G e).G.Adj d z = scores F G.Adj d z := by
  exact iso_equal e.symm (fun _ _ => Iff.rfl) F d z

theorem label_optimum (G : SimpleGraph V) (e : V ≃ Fin n) (F : Coeff) (d : ℕ) (z : ℝ) :
    optimum F (label G e).G.Adj d z = optimum F G.Adj d z := by
  rw [optimum,label_scores, optimum]

theorem label_envelope (G : SimpleGraph V) (e : V ≃ Fin n) (F : Coeff) (z : ℝ) :
    envelope F (label G e).G.Adj z = envelope F G.Adj z := by
  simp only [envelope,spectrum,label_scores]

theorem label_strict (G : SimpleGraph V) (e : V ≃ Fin n) (F : Coeff) :
    strict F (label G e).G.Adj = strict F G.Adj := by
  exact label_envelope _ _ _ _

theorem label_soft (G : SimpleGraph V) (e : V ≃ Fin n) (F : Coeff) :
    soft F (label G e).G.Adj = soft F G.Adj := by
  simp only [soft,label_envelope]

theorem label_capped (G : SimpleGraph V) (e : V ≃ Fin n) (F : Coeff) (d : ℕ) (z : ℝ) :
    capped F (label G e).G.Adj d z = capped F G.Adj d z := by
  simp only [capped,label_optimum]

omit [Fintype V] in
theorem label_adj (G : SimpleGraph V) (e : V ≃ Fin n) (x y : V) :
    (label G e).G.Adj (e x) (e y) ↔ G.Adj x y := by
  simp only [label,SimpleGraph.comap_adj,Equiv.symm_apply_apply]

omit [Fintype V] in
theorem label_connected (G : SimpleGraph V) (e : V ≃ Fin n) :
    (label G e).G.Connected ↔ G.Connected := by
  have i : (label G e).G ≃g G := ⟨e.symm,Iff.rfl⟩
  exact i.connected_iff

end BoundaryDomains.Effective
