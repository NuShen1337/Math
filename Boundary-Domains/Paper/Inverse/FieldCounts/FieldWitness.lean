import Paper.Inverse.FieldFrames.FieldColumns
import Theoretical.Inverse.FieldFrames.ResidualPlane
import Paper.Inverse.GraphScore.SharpPrice

/-! # Field-valued witnesses retaining exactly the kernel dimension -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program Factor

theorem Row.contact_rank (p : Row V) (h : Orthogonal Z) {Y : Table V m} (hy : Feasible F Y) :
    (plane (p.trailCol Z Y) * plane (p.signCol Z)).rank = (p.value Y).rank := by
  have ha := factor_pos (Finset.card_pos.mpr p.ends_nonempty)
  have hb := factor_pos (Finset.card_pos.mpr p.path_nonempty)
  rw [planes_rank (p.trail_iso h hy) (p.sign_iso h),p.inner Y h,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by positivity))]

variable (L : J → Row V) {Y : Table V m}

theorem field_witness (hm : copies F ∣ m) (hy : Feasible F Y) :
    ∃ (P : Table (Node L) (11*m)) (X : Table J (11*m)),
      Fits F (sharpEdge L) 0 (Sum.elim P X) ∧
      (∀ b, totalRank (P ∘ (setup L).layout.label b) = 11*m) ∧
      ∀ j, (X j).rank + ((L j).value Y).rank = m := by
  let U : V → Forms.Frame m := fun v => ⟨Y v,(hy v).1⟩
  have h := standard_orthogonal m
  obtain ⟨P,hp,hw,ht,hf⟩ := field_columns L U hm (fun v => (hy v).2) h (standard_entries F m)
  choose X hx ha hb hc hr using fun j =>
    strict_part (hp.proj (Wnode L j)) (hp.proj (Tnode L j))
      (F := F) (hp.coeff _) (hp.coeff _)
  have hs := sharp_fits L P X ⟨hp.proj,fun _ _ _ => trivial,hp.edge⟩ hx hb
    (fun j => norm_le_zero_iff.mpr (hc j)) le_rfl
  refine ⟨P,X,⟨hs.proj,?_,hs.edge⟩,hf,fun j => ?_⟩
  · rintro (i|j)
    · exact hp.coeff i
    · exact ha j
  · have he := hr j
    rw [hw j,ht j,show tuple U = Y from rfl,(L j).contact_rank h hy,
      plane_rank ((L j).trail_iso h hy)] at he
    exact he

end BoundaryDomains.Compiler
