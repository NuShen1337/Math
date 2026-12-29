import Theoretical.Foundations.Busy.GraphTransport
import Theoretical.Foundations.Busy.ProgramGraphRun
import Theoretical.Foundations.Padded.PaddedSize

/-! # Transporting the finite game estimates to the numbered graphs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation

variable {F : Samples} {e n : ℕ}

theorem Samples.pad_order (F : Samples) (h : F.N e ≤ n) : (F.pad e n).n = n := by
  change 8*(F.table e).n + (8*F.m e-3) + (n-F.N e) = n
  rw [← F.N_eq]
  omega

theorem Samples.bound_eq (F : Samples) (e : ℕ) :
    (F.bound e : ℝ) = capValue (F.m e) (Halt e) := by
  by_cases h : Halt e <;> simp [Samples.bound,capValue,h]

theorem Samples.padded_score (F : Samples) (e n d : ℕ) (z : ℝ) :
    (F.pad e n).S d z = optimum .complex
      (padded (F.table e).G (F.m e) (n-F.N e)).Adj d z := by
  rw [F.pad_label,Graph.S,label_optimum]

theorem Samples.base_score (F : Samples) (e d : ℕ) (z : ℝ) :
    (F.core e).S d z = optimum .complex (base (F.table e).G (F.m e)).Adj d z := by
  rw [F.core_label,Graph.S,label_optimum]

theorem Samples.padded_value (F : Samples) (e n : ℕ) (z : ℝ) :
    (F.pad e n).B z = envelope .complex
      (padded (F.table e).G (F.m e) (n-F.N e)).Adj z := by
  rw [F.pad_label,Graph.B,label_envelope]

theorem Separated.connected (h : Separated F) (e n : ℕ) : (F.pad e n).G.Connected := by
  have c := h.witness e
  have hn : Nonempty (Fin (F.table e).n) := Fintype.card_pos_iff.mp c.size_pos
  rw [F.pad_label,label_connected]
  exact padded_connected _ c.cap_pos _

theorem Separated.rho (h : Separated F) (hn : F.N e ≤ n) :
    4*((baseSize (F.table e).G (F.m e) : ℝ) + (↑(n-F.N e) : ℝ)) * radius n ≤ 1 := by
  have hp : 0 < F.N e := (h.witness e).base_pos
  have hpos : 0 < n := hp.trans_le hn
  change 4*((F.N e : ℝ)+(↑(n-F.N e) : ℝ)) * _ ≤ _
  rw [← Nat.cast_add, Nat.add_sub_of_le hn]
  unfold radius
  push_cast
  exact le_of_eq (by field_simp)

end BoundaryDomains.Effective
