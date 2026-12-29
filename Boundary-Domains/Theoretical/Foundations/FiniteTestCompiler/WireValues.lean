import Statement.Foundations.FiniteTestCompiler.PlugNumbers
import Theoretical.Foundations.FiniteTestCompiler.PackedTest

/-! # The numeric lookup agrees with the syntactic choice of port -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

theorem packet_signal (a : Port) (t : Clause (Fin d)) :
    fromClause d (packet t) a = signalNumber (insertion t a) := by
  cases t <;> cases a <;> rfl

theorem signal_at (p : Inversion) (i : TestsOf p) (a : Port) :
    valueAt p (ordinal p i) a = signalNumber (plug p.clause i a) := by
  rcases i with ⟨i,j⟩|(_|k)
  · simp only [ordinal,valueAt,edge_block i j,ite_true]
    cases a <;> first | rfl | exact read_first i j | exact read_second i j
  · simp only [ordinal,valueAt,optionNumber,add_zero,lt_self_iff_false,ite_false,ite_true]
    cases a <;> rfl
  · let b := (p.vars+1)*(p.vars+1)
    have hf : ¬ b+(k.val+1) < b := by omega
    have hn : b+(k.val+1) ≠ b := by omega
    unfold b at hf hn
    simp only [ordinal,valueAt,optionNumber,hf,hn,ite_false,Nat.add_sub_cancel_left,
      Nat.add_sub_cancel,rowData,dite_eq_left k.isLt]
    exact packet_signal a (p.clause k)

end BoundaryDomains.Bounded
