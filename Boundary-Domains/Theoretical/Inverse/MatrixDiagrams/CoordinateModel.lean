import Theoretical.Inverse.MatrixDiagrams.LawsRead
import Theoretical.Inverse.Programs.TraceThreshold

/-! # Every finite subdiagram admits simultaneous HS models -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem coordinate_model [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
    (M : MatrixEmbedding τ) (b : R → ℕ) (T : ∀ i, Table (R × Bool) (M.dim i))
    (hf : ∀ i, Feasible .complex (T i)) (ht : ∀ i r, eval (T i) (nameValue b r) = M.value r i)
    (s : Finset (Laws R)) : Nonempty (HSModel .complex (fun j : ↥s => relations b j.val)) := by
  obtain ⟨u,_,hp,hu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have h (n : ℕ) :
      ∃ i, 0 < M.dim i ∧ ∀ j : ↥s, hsSquare (eval (T i) (relations b j.val)) < u n := by
    apply (M.positive.and _).exists
    apply eventually_all.mpr
    intro j
    have he := coordinate_law M b T ht j.val
    unfold negligible at he
    exact he.eventually_lt_const (hp n)
  choose i hi he using h
  refine ⟨⟨fun n => M.dim (i n),hi,fun n => T (i n),fun n => hf _,fun j => ?_⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => hs_nonneg _) (fun n => (he n j).le)

end BoundaryDomains.RankRing
