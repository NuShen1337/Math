import Statement.Foundations.FiniteTestFormula.PacketData

/-! # Independent computation of a clause tag and its three numeric fields -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

def Access (S : Frame A) (v : A → Packet) : Prop :=
  Quick S (fun a => (v a).kind) ∧ Quick S (fun a => (v a).first) ∧
    Quick S (fun a => (v a).second) ∧ Quick S (fun a => (v a).third)

end BoundaryDomains.Bounded
