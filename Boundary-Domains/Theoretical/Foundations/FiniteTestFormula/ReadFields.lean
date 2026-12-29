import Theoretical.Foundations.FiniteTestFormula.ReadTags
import Theoretical.Foundations.FiniteTestFormula.PacketStart
import Theoretical.Foundations.FiniteTestLoops.LoopClosure

/-! # A timed scan from the header to any requested input clause -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

variable {p : A → Inversion}

theorem offset_at (hp : Pull inversionInput S p) (hx : Quick S x) :
    Quick S (fun a => cursor (p a) (min (x a) (p a).count)) := by
  have hz := (input_vars.comp hp).succ.add (input_count.comp hp).succ
  have hn := hx.min (input_count.comp hp)
  have hv : Quick (extend (extend S)) (fun x => x.2 +
      (readPacket (S x.1.1).word x.2).span) :=
    Quick.index.add (packets_at Quick.index).length
  apply Quick.loop (seq := fun a => cursor (p a)) hn Quick.length
    (hz.ext (fun _ => (start_cursor _).symm)) hv
  · intro a i _
    rw [← hp.1 a]
    exact cursor_le _ _
  · intro a i hi
    have hi' := (lt_min_iff.mp hi).2
    rw [← hp.1 a]
    exact cursor_succ _ hi'

theorem read_fields (hp : Pull inversionInput S p) (hx : Quick S x) :
    Access S (fun a => rowData (p a) (x a)) := by
  apply (Access.default (hx.lt (input_count.comp hp)) (packets_at (offset_at hp hx))).ext
  intro a
  rw [← hp.1 a]
  change (if x a < (p a).count then readPacket (inversionCode (p a))
    (cursor (p a) (min (x a) (p a).count)) else _) = rowData _ _
  by_cases h : x a < (p a).count
  · simp only [h,ite_true,rowData,dite_eq_left,min_eq_left h.le,cursor_hits (p a) h]
  · simp [rowData,h]

end BoundaryDomains.Bounded
