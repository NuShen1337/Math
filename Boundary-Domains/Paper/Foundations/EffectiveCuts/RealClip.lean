import Paper.Foundations.EffectiveCuts.BranchValue

/-! # Exact arithmetic of a clipped comparison on a labelled graph -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.branch_formula (U : UnitGraph) (H : Graph) {k M : ℕ}
    (hk : 0 < k) (hm : 0 < M) (hs : H.n + k*(U.cap-1) ≤ M) :
    let Y := U.branch H k M
    Y.G.Connected ∧ Clip.plateau Y.G M ∧ Y.A = M ∧
      Y.v = max 0 (H.a + (k:ℝ)*U.cap - M) := by
  have hs' : Fintype.card (Fin H.n) + k*(U.cap-1) ≤ M := by simpa using hs
  obtain ⟨hc,hp,hg⟩ := Clip.clipped_plateau U.values hk hm hs' H.G
  rw [U.label_branch]
  refine ⟨(label_connected _ _).mpr hc,?_,?_,?_⟩
  · intro F d hd
    exact (label_optimum _ _ _ _ _).trans (hp F d hd)
  · exact (label_strict _ _ _).trans (Clip.plateau_value hp .complex)
  · unfold Graph.v Clip.gap
    rw [label_strict,label_soft]
    exact hg

theorem UnitGraph.formula (U : UnitGraph) (H : Graph) (p : ℕ) :
    let Y := U.raise H p
    Y.G.Connected ∧ Clip.plateau Y.G (U.mass H p) ∧
      Y.A = U.mass H p ∧ Y.v = max 0 (H.a - p) := by
  obtain ⟨hk,hm,hs⟩ := U.size_room H p
  obtain ⟨hc,hp,ha,hv⟩ := U.branch_formula H hk hm hs
  refine ⟨hc,hp,ha,hv.trans ?_⟩
  congr 1
  unfold mass
  push_cast
  ring

end BoundaryDomains.Effective
