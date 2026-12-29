import Theoretical.Foundations.Alternation.QuantumNumber

/-! # Monotonicity of the three independence parameters -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable [Fintype W]

theorem independent_le (f : Gᶜ →g Hᶜ) : G.indepNum ≤ H.indepNum := by
  obtain ⟨s,h⟩ := G.exists_isNIndepSet_indepNum
  have hx {u v : V} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) :
      f u ≠ f v ∧ ¬ H.Adj (f u) (f v) :=
    (H.compl_adj _ _).mp (f.map_adj ((G.compl_adj _ _).mpr ⟨hne,h.1 hu hv hne⟩))
  have hi : Set.InjOn f s := fun _ hu _ hv he => Classical.byContradiction fun hl => (hx hu hv hl).1 he
  have hu : H.IsIndepSet (s.image f) := by
    intro i h1 j h2 hij
    obtain ⟨u,hU,rfl⟩ := mem_image.mp h1
    obtain ⟨v,hV,rfl⟩ := mem_image.mp h2
    exact (hx hU hV (fun he => hij (congrArg f he))).2
  have hb := hu.card_le_indepNum
  rw [card_image_of_injOn hi,h.2] at hb
  exact hb

variable [Fintype V]

theorem quantum_le (f : Gᶜ →g Hᶜ) (F : Coeff) :
    quantumNumber F G ≤ quantumNumber F H := by
  obtain ⟨d,hd,P,hp⟩ := (quantum_maximum F G).1
  exact (quantum_maximum F H).2 ⟨d,hd,_,push_measurements f hp⟩

theorem packing_le (f : Gᶜ →g Hᶜ) (F : Coeff) (d : ℕ) :
    optimum F G.Adj d 0 ≤ optimum F H.Adj d 0 := by
  obtain ⟨P,hp,he⟩ := optimum_attained F G.Adj d le_rfl
  have heq : score (foldTable f P) = score P := by rw [score,push_rank f hp,score]
  exact he.symm.le.trans (heq.symm.le.trans (push_fits f hp).le_optimum)

theorem three_parameters (f : Gᶜ →g Hᶜ) (g : Hᶜ →g Gᶜ) :
    G.indepNum = H.indepNum ∧ (∀ F, quantumNumber F G = quantumNumber F H) ∧
      ∀ F d, optimum F G.Adj d 0 = optimum F H.Adj d 0 :=
  ⟨le_antisymm (independent_le f) (independent_le g),
    fun F => le_antisymm (quantum_le f F) (quantum_le g F),
    fun F d => le_antisymm (packing_le f F d) (packing_le g F d)⟩

end BoundaryDomains.Flips
