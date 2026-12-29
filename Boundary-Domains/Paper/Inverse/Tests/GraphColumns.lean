import Paper.Inverse.Tests.ThreeAxes
import Paper.Inverse.Tests.FourAxes
import Paper.Inverse.Tests.RunArcs
import Paper.Inverse.Tests.EndArcs
import Paper.Inverse.Tests.PrivateFrames
import Paper.Inverse.Paths.EquationColumns

/-! # Joint realization of every test and every shortened equation -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V) (U : V → Forms.Frame m)

theorem satisfies_contacts (u : Trial L) (w : Core L × Bool) (hw : w ∈ contactsAt L u) :
    obey L U (script L U u) w := by
  rcases u with u|x|⟨j,_|_⟩
  · exact triangle_obey L U u w hw
  · exact copy_obey L U x w hw
  · exact path_obey L U j w hw
  · exact signs_obey L U j w hw

theorem all_contacts (h : Orthogonal Z) (u : Trial L) :
    (tracked L U Z u)ᴴ * tracked L U Z u = 1 ∧
    (∀ i ∉ (setup L).support u, spaces Z i * tracked L U Z u = 0) ∧
    ∀ w ∈ (setup L).ports u, onAxes (setup L) (loadReader L U) Z w.1 w.2 * tracked L U Z u = 0 := by
  exact contact_frame h (setup L) (loadReader L U) u (script L U u)
    (supports_nonempty L u) (supports_unitary L U u) (supports_zero L U u)
    (satisfies_contacts L U u)

theorem graph_columns {Z : Axes (11*m) m} (h : Orthogonal Z) :
    ∃ P : Table (Node L) (11*m), Fits .complex (setup L).control 0 P ∧
      (∀ j, P (Wnode L j) = plane ((L j).trailCol Z (tuple U))) ∧
      (∀ j, P (Tnode L j) = plane ((L j).signCol Z)) ∧
      ∀ b, totalRank (P ∘ (setup L).layout.label b) = 11*m := by
  have ht := all_contacts L U h
  obtain ⟨P,hp,he,hf⟩ := fill_control (setup L) (loadReader L U) h (tracked L U Z)
    (fun u => (ht u).1) (fun u => (ht u).2.1) (fun u => (ht u).2.2)
  exact ⟨P,hp,fun j => he (Wsite L j),fun j => he (Tsite L j),hf⟩

theorem graph_witness (hz : 0 ≤ z) :
    ∃ (P : Table (Node L) (11*m)) (X : Table J (11*m)), Fits .complex (setup L).control 0 P ∧
      (∀ b, totalRank (P ∘ (setup L).layout.label b) = 11*m) ∧
      ∀ j, (P (Wnode L j)).rank = m ∧ IsProjection (X j) ∧ P (Wnode L j) * X j = X j ∧
        ‖P (Tnode L j) * X j‖ ≤ z ∧ (X j).rank + badCount ((L j).value (tuple U)) z = m := by
  have h := standard_orthogonal m
  obtain ⟨P,hp,hw,ht,hf⟩ := graph_columns L U h
  choose X ha hb hc he using fun j => (L j).data_vertex h (tuple_feasible U) hz
  refine ⟨P,X,hp,hf,fun j => ?_⟩
  rw [hw j,ht j]
  exact ⟨plane_rank ((L j).trail_iso h (tuple_feasible U)),ha j,hb j,hc j,he j⟩

end BoundaryDomains.Compiler
