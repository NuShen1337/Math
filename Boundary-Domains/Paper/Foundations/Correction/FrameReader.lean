import Theoretical.Foundations.Correction.ComplementLines
import Theoretical.Foundations.Correction.FrameCoordinates
import Paper.Foundations.Reader.FieldExtension

/-! # Realization on the prescribed axes over every coefficient field -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

theorem frame_reader (F : Coeff) (hk : 4 ≤ k+1) (j : Fin k) :
    ∃ W : Table Vertex (k+1), Fits F edge 0 W ∧
      W (selected false) = line 0 ∧ W (selected true) = line j.succ ∧
      ∀ p, totalRank (W ∘ block p) = k+1 := by
  let f := indices hk j
  let A := activeLines f
  let Z (a) := unitCol (f a)
  have hc := active_clique (index_inj hk j)
  have hb : Bases (completed A ∘ Sum.inl) Z :=
    ⟨fun _ => col_iso _,fun _ => col_line _⟩
  obtain ⟨ha,he⟩ := shift_axis (f (false,false)) (f (true,false))
  obtain ⟨W,hW,hw,hr,_⟩ := reader_extend_field (completed A) (completed_clique hc)
    (completed_full hc) (completed_field F f) hb (fun _ => col_field F _) ha he
  have hf (b : Bool) : W (selected b) = line (f (b,false)) :=
    congrFun hw (.inl (b,false))
  exact ⟨W,hW,by rw [hf]; unfold f; rw [index_zero],
    by rw [hf]; unfold f; rw [index_succ],hr⟩

theorem assembled_arm {Y : Fin k → Table Vertex (k+1)}
    (h₀ : ∀ j, Y j (selected false) = line 0)
    (h₁ : ∀ j, Y j (selected true) = line j.succ) (j : Fin k) :
    assemblePairs Y ∘ atPair j = Y j := by
  funext v
  rw [Function.comp_apply,atPair]
  split
  · next h => rw [h,h₀]; rfl
  · split
    · next h => rw [h,h₁]; rfl
    · rfl

end BoundaryDomains.Correction
