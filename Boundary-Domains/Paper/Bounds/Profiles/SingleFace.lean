import Paper.Bounds.Profiles.UnitCopies

/-! # The two losses on the doubled graph in unordered-edge units -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Matrix Plateau
open scoped Matrix Matrix.Norms.L2Operator Classical

theorem single_face_example :
    ∃ (B : ℕ) (V : Type) (_ : Fintype V) (H : SimpleGraph V) (D : V → V → Prop),
      3 ≤ B ∧ Fintype.card V = 2*(12*B-1) ∧
      (∀ u v, H.Adj u v ↔ D u v ∨ D v u) ∧ (∀ u v, D u v → ¬ D v u) ∧
      (edges D).card = H.edgeFinset.card ∧
      strict .complex H.Adj = 2*(B:ℝ)-2 ∧ soft .complex H.Adj = 2*(B:ℝ) ∧
      gap D = 2 ∧ (2*(B:ℝ)-2,0) ∈ region D ∧
      IsLeast ((fun x => 2*(B:ℝ) - x.1 + x.2) '' region D) 2 ∧
      IsLeast ((fun x => 2*(B:ℝ) - x.1 + x.2) ''
        {x ∈ region D | x.1 = 2*(B:ℝ)}) (topPrice D) ∧
      4 ≤ topPrice D ∧ gap D < topPrice D := by
  obtain ⟨B,V,hV,G,E,hb,_,hn,h,ha,_,hs,ht⟩ := oriented_unit_graph
  obtain ⟨H,_,hc,hac,he⟩ := oriented_copies 2 h ha
  have hi (v) : ¬ E v v := fun e => ha v v e e
  obtain ⟨hs',ht',hg,hx,h₁,h₂,hp,hlt⟩ :=
    unit_copy_extrema (k := 2) (by decide) hi hs ht
  obtain ⟨hsH,htH⟩ := single_endpoints hc .complex
  norm_num only [Nat.cast_ofNat, show (2:ℝ)^2 = 4 by norm_num] at hs' ht' hg hx h₁ h₂ hp
  refine ⟨B,V × Fin 2,inferInstance,H,copiesOf E 2,hb,?_,hc,hac,he,hsH.symm.trans hs',
    htH.symm.trans ht',hg,hx,h₁,h₂,hp,hlt (by decide)⟩
  rw [Fintype.card_prod,Fintype.card_fin,hn,mul_comm]

end BoundaryDomains.Bounds.Loss
