import Theoretical.Foundations.EffectiveCuts.InputCoding
import Paper.Foundations.EffectiveCuts.SoftTest

/-! # Upper bounds supplied by a partition or a clique count -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation FiniteTest

theorem partition_level (q : Computes Zero query) : PiTwo FullPartition := by
  have he : Run Zero (fun w : Coloured => (w.1,(w.2.1:ℚ))) :=
    Run.fst.pair Run.snd.left.toRat
  apply (check_colouring.piTwo.and ((high_level q).comp he)).ext
  intro w
  change Colouring w ∧ ((w.2.1:ℚ):ℝ) ≤ w.1.a ↔ Colouring w ∧ w.1.a = (w.2.1 : ℝ)
  rw [Rat.cast_natCast]
  exact ⟨fun h => ⟨h.1,le_antisymm h.1.cap h.2⟩,fun h => ⟨h.1,h.2.ge⟩⟩

theorem saturation_level (q : Computes Zero query) : PiTwo Saturates := by
  have he : Run Zero (fun w : Graph × ℕ => (w.1,(w.2:ℚ))) := Run.fst.pair Run.snd.toRat
  apply (computes_partition.piTwo.and ((high_level q).comp he)).ext
  intro w
  change HasPartition w.1.G w.2 ∧ ((w.2:ℚ):ℝ) ≤ w.1.a ↔
    HasPartition w.1.G w.2 ∧ w.1.a = (w.2 : ℝ)
  rw [Rat.cast_natCast]
  exact ⟨fun h => ⟨h.1,le_antisymm (h.1.soft_le .complex) h.2⟩,
    fun h => ⟨h.1,h.2.ge⟩⟩

end BoundaryDomains.Effective
