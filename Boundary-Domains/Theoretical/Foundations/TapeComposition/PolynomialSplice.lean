import Theoretical.Foundations.TapeComposition.MachineGrowth
import Theoretical.Foundations.TapeComposition.ProgramSplice

/-! # Composition with the designated input, shared intermediate alphabet and output -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {A B D I J O : Type} {u : A → List I} {v : B → List J} {w : D → List O}
  {f : A → B} {g : B → D}

theorem compose_timed (U : TM2ComputableInPolyTime u v f)
    (V : TM2ComputableInPolyTime v w g)
    (hu : ∀ i, Finite (U.tm.Γ i)) (hv : ∀ i, Finite (V.tm.Γ i)) :
    ∃ W : TM2ComputableInPolyTime u w (g ∘ f),
      W.tm = splice (V.inputAlphabet.trans U.outputAlphabet.symm) ∧
      W.time = jointBudget U.tm U.time V.time ∧ ∀ i, Finite (W.tm.Γ i) := by
  let e := V.inputAlphabet.trans U.outputAlphabet.symm
  let out := ((secondPort e).letters V.tm.k₁).symm.trans V.outputAlphabet
  refine ⟨{ tm := splice e
            inputAlphabet := U.inputAlphabet
            outputAlphabet := out
            time := jointBudget U.tm U.time V.time
            outputsFun := ?_ },rfl,rfl,finite_splice e hu hv⟩
  intro a
  obtain ⟨⟨m,hm⟩,hmt⟩ := U.outputsFun a
  obtain ⟨⟨n,hn⟩,hnt⟩ := V.outputsFun (f a)
  refine ⟨⟨m+n,?_⟩,(Nat.add_le_add hmt hnt).trans (joint_time U V a)⟩
  have he : ((v (f a)).map V.inputAlphabet.symm).map e =
      (v (f a)).map U.outputAlphabet.symm := by
    rw [List.map_map]
    simp [e,Function.comp_def]
  have h1 : (flip bind U.tm.step)^[m] (some (initList U.tm ((u a).map U.inputAlphabet.symm))) =
      some (haltList U.tm (((v (f a)).map V.inputAlphabet.symm).map e)) := by
    rw [he]
    exact hm
  have h2 := splice_steps e _ _ ((w (g (f a))).map V.outputAlphabet.symm) m n h1 hn
  erw [List.map_map] at h2
  exact h2

theorem compose_machine (U : TM2ComputableInPolyTime u v f)
    (V : TM2ComputableInPolyTime v w g)
    (hu : ∀ i, Finite (U.tm.Γ i)) (hv : ∀ i, Finite (V.tm.Γ i)) :
    ∃ W : TM2ComputableInPolyTime u w (g ∘ f), ∀ i, Finite (W.tm.Γ i) := by
  obtain ⟨W,_,_,hw⟩ := compose_timed U V hu hv
  exact ⟨W,hw⟩

end BoundaryDomains.FiniteTape
