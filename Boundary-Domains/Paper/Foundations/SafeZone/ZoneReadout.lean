import Theoretical.Foundations.SafeZone.ZoneRecognition
import Paper.Foundations.EffectiveCuts.RealClip
import Theoretical.Foundations.Safe.CapRead

/-! # Reading a recognized plateau at order one -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem UnitGraph.zone_structure {U : UnitGraph} {T : Graph} (h : U.zone T) :
    T.G.Connected ∧ ∃ M : ℕ, 0 < M ∧ Clip.plateau T.G M ∧ T.A = M := by
  obtain ⟨H,k,M,hk,hM,hr,⟨i⟩⟩ := h
  obtain ⟨hc,hp,ha,_⟩ := U.branch_formula H hk hM hr
  refine ⟨i.connected_iff.mpr hc,M,hM,?_,(same_strict i).trans ha⟩
  intro F d hd
  unfold optimum
  rw [iso_equal i.toEquiv (fun _ _ => i.map_rel_iff.symm)]
  exact hp F d hd

theorem UnitGraph.zone_order_one {U : UnitGraph} {T : Graph} (h : U.zone T) :
    (value (T,1,0):ℝ) = T.A := by
  obtain ⟨_,M,_,hp,ha⟩ := UnitGraph.zone_structure h
  rw [value_eq _ Nat.one_pos le_rfl,Rat.cast_zero,ha]
  exact hp _ _ Nat.one_pos

end BoundaryDomains.Effective
