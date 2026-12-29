import Theoretical.Inverse.PlateauOrders.WindowOrientation
import Paper.Inverse.Programs.ReturnList
import Paper.Inverse.Continuity.SharpEndpoints
import Paper.Inverse.Continuity.LightModels

/-! # The return program for one orientation of each edge -/

noncomputable section
namespace BoundaryDomains.Program

open Plateau Compiler Short
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {E : V → V → Prop}

theorem oriented_tests (h : ∀ u v, G.Adj u v ↔ E u v ∨ E v u) :
    (∀ d, 0 < d → ∀ z, 0 ≤ z → z ≤ 1/2 →
      price .complex (returnList E) d z = (Fintype.card V:ℝ) - optimum .complex G.Adj d z) ∧
    (∀ F d, 0 < d → price F (returnList E) d 0 =
      (Fintype.card V:ℝ) - optimum F G.Adj d 0) := by
  constructor
  · intro d hd z hz ht
    rw [return_price E hd hz ht,orientation_optimum h]
  · intro F d hd
    rw [return_strict F E hd,orientation_optimum h]

theorem single_return (G : SimpleGraph V) :
    ∃ E : V → V → Prop, (∀ u v, G.Adj u v ↔ E u v ∨ E v u) ∧
      (∀ u v, E u v → ¬ E v u) ∧
      Fintype.card (TestIndex E) = Fintype.card V + G.edgeFinset.card ∧
      (∀ d, 0 < d → ∀ z, 0 ≤ z → z ≤ 1/2 →
        price .complex (returnList E) d z = (Fintype.card V:ℝ) - optimum .complex G.Adj d z) ∧
      (∀ F d, 0 < d → price F (returnList E) d 0 =
        (Fintype.card V:ℝ) - optimum F G.Adj d 0) ∧
      ∃ p : Fin (rows (returnList E)).length → Row (Wires (returnList E)),
      ∃ H : SimpleGraph (Sharp p (2^240)),
      let Q := (quota p (2^240):ℝ)
      (∀ j, ∀ {m : ℕ} (Y : Table (Wires (returnList E)) m),
        (p j).value Y = eval Y (shorten (returnList E) j)) ∧
      (∀ F d z, optimum F H.Adj d z = optimum F (sharpGraph p (2^240)) d z) ∧
      (∀ d, 0 < d → optimum .complex H.Adj (11*d) 0 =
        Q - Fintype.card V + optimum .complex G.Adj d 0) ∧
      strict .complex H.Adj = Q - Fintype.card V + strict .complex G.Adj ∧
      soft .complex H.Adj = Q - Fintype.card V + soft .complex G.Adj ∧
      soft .complex H.Adj - strict .complex H.Adj =
        soft .complex G.Adj - strict .complex G.Adj := by
  obtain ⟨R,hs,hu,hc⟩ := orientation_count G
  have ht : Fintype.card (TestIndex R) = Fintype.card V + G.edgeFinset.card := by
    let e : {a : V × V // R a.2 a.1} ≃ ↥(edges R) :=
      ⟨fun a => ⟨a.1.swap,by simpa [edges] using a.2⟩,
       fun a => ⟨a.1.swap,by simpa [edges] using a.2⟩,
       fun _ => rfl,fun _ => rfl⟩
    unfold TestIndex
    rw [Fintype.card_sum,Fintype.card_congr e,Fintype.card_coe,hc]
  obtain ⟨p,hp⟩ := short_rows (returnList R)
  obtain ⟨H,he⟩ := sharp_simple p (2^240)
  obtain ⟨ha,hb⟩ := oriented_tests hs
  refine ⟨R,hs,hu,ht,ha,hb,p,H,hp,he,?_⟩
  have hn := same_endpoints (orientation_optimum hs .complex)
  simp only [← orientation_optimum hs,← hn.1,← hn.2]
  apply same_gap R H.Adj (zero_lt_one.trans_le (compiler_factor (returnList R)))
    (by norm_num : (0:ℝ) < 1/2^102)
  intro m hm z hz ht'
  rw [he]
  exact compile_complex (returnList R) p (fun j => hp j) hm hz ht'

end BoundaryDomains.Program
