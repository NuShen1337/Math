import Theoretical.Foundations.SafeZone.BranchNumbers
import Theoretical.Foundations.EffectiveCuts.BranchRuns
import Theoretical.Foundations.EffectiveGraphs.PermutationRead

/-! # The finite checks for a proposed numbered decomposition -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.branch_check (U : UnitGraph) {T : A → Graph}
    {h b k M : A → ℕ} (ht : Run X T) (hh : Run X h) (hb : Run X b)
    (hk : Run X k) (hM : Run X M) :
    Computes X (fun a =>
      0 < k a ∧ 0 < M a ∧ h a + k a * (U.cap-1) ≤ M a ∧
      Nonempty ((T a).G ≃g (U.branch (fromBits (h a) (b a)) (k a) (M a)).G)) := by
  have hs := (hh.nadd (hk.nmul (.const (U.cap-1)))).nle hM
  have he := ht.isomorphic ((hh.fromBits hb).branch hk hM U)
  exact ((Run.const 0).nlt hk).and (((Run.const 0).nlt hM).and (hs.and he))

end BoundaryDomains.Effective
