import Statement.Foundations.EffectiveGraphs.PermutationData
import Theoretical.Foundations.EffectiveGraphs.EdgeRead

/-! # Finite function codes detect isomorphism -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem isomorphism_test (T U : Graph) :
    T.n = U.n ∧ (∃ k < U.n^T.n, edgeBijection T U k) ↔ Nonempty (T.G ≃g U.G) := by
  constructor
  · rintro ⟨h, k,hk,he⟩
    let f := finFunctionFinEquiv.symm (⟨k,hk⟩ : Fin (U.n^T.n))
    have hf : Function.Bijective f := by
      apply (Fintype.bijective_iff_injective_and_card f).mpr
      refine ⟨?_, by simpa using h⟩
      exact fun x y e => Fin.ext ((he _ x.isLt _ y.isLt).1 (congrArg Fin.val e))
    refine ⟨⟨Equiv.ofBijective f hf,?_⟩⟩
    intro x y
    exact (Graph.at_fin (U:=U) (f x) (f y)).symm.trans
      ((he _ x.isLt _ y.isLt).2.symm.trans (Graph.at_fin (U:=T) x y))
  · rintro ⟨f⟩
    let k := finFunctionFinEquiv f
    have hc (i : Fin T.n) : colour U.n k i = (f i).val := by
      change (finFunctionFinEquiv.symm (finFunctionFinEquiv f) i).val = _
      rw [Equiv.symm_apply_apply]
    refine ⟨by simpa using Fintype.card_congr f.toEquiv, k,k.isLt, ?_⟩
    intro i hi j hj
    let x : Fin T.n := ⟨i,hi⟩
    let y : Fin T.n := ⟨j,hj⟩
    rw [show colour U.n k i = (f x).val from hc x,
      show colour U.n k j = (f y).val from hc y]
    refine ⟨fun h => congrArg Fin.val (f.injective (Fin.ext h)),?_⟩
    exact (Graph.at_fin (U:=T) x y).trans (f.map_rel_iff.symm.trans
      (Graph.at_fin (U:=U) (f x) (f y)).symm)

end BoundaryDomains.Effective
