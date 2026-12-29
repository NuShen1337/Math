import Paper.Foundations.RefineOffset.UniformOffsets
import Paper.Foundations.EffectiveCuts.RealClip

/-! # Clipping with the supplied multiplier and a variable offset -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

theorem UnitGraph.prescribed_clip (U : UnitGraph) :
    ∃ (Y : Graph × ℚ × ℕ × ℚ → Graph) (M : Graph × ℚ × ℕ × ℚ → ℕ),
      Run Zero Y ∧ Run Zero M ∧
      ∀ (T : Graph) (q : ℚ) (s : ℕ) (η : ℚ), 1 ≤ s → 0 ≤ η →
        ∀ i : ℤ, (s:ℚ)*q = i →
        let G := Y (T,q,s,η)
        let m := M (T,q,s,η)
        U.zone G ∧ G.G.Connected ∧ Clip.plateau G.G m ∧ G.A = (m:ℝ) ∧
          G.v = max 0 ((η:ℝ)+(s:ℝ)*(T.a-(q:ℝ))) := by
  obtain ⟨R,N,hR,hN,he⟩ := uniform_offsets
  have hr : Run Zero (fun t : Graph × ℚ × ℕ × ℚ => (t.2.2.1:ℚ)*t.2.1) :=
    Run.snd.right.left.toRat.qmul Run.snd.left
  obtain ⟨p,b,hp,hb,hs⟩ := hr.integer_parts
  let H (t : Graph × ℚ × ℕ × ℚ) :=
    ((t.1.copies t.2.2.1).union (R t.2.2.2)).union (Graph.empty (b t))
  have hH : Run Zero H :=
    ((Run.fst.copies Run.snd.right.left).union (hR.comp Run.snd.right.right)).union hb.empty
  have hu := hp.nadd (hN.comp Run.snd.right.right)
  refine ⟨_,_,hH.raise hu U,hH.mass hu U,fun T q s η _ hη i hi => ?_⟩
  obtain ⟨hc,hc',ha,hv⟩ := U.formula (H (T,q,s,η)) (p (T,q,s,η)+N η)
  refine ⟨U.in_zone _ _,hc,hc',ha,hv.trans ?_⟩
  have hq : (s:ℝ)*(q:ℝ) = (p (T,q,s,η):ℝ)-(b (T,q,s,η):ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_natCast] using hs (T,q,s,η) i hi
  have hy : (R η).a = (N η:ℝ)+(η:ℝ) := (he η hη .complex).2
  congr 1
  change ((((T.copies s).union (R η)).union (Graph.empty (b (T,q,s,η)))).a -
    ((p (T,q,s,η)+N η:ℕ):ℝ)) = _
  rw [Graph.union_soft,Graph.union_soft,Graph.copies_soft,Graph.empty_soft,hy,
    Nat.cast_add,mul_sub,hq]
  ring

end BoundaryDomains.Effective
