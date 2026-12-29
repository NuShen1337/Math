import Theoretical.Bounds.Diagram.InstallDiagram
import Theoretical.Bounds.Diagram.DiagramLift
import Paper.Bounds.Panel.RankPair

/-! # Installing all tests at a single multiple of the starting order -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

variable [Fintype I] {D : Diagram I R K} {P : Table (Option I) d}
  {T : Table K d} {U : Table R d}

theorem write_diagram (h : Display D F s P T U) (hl : 4*s ≤ d) :
    ∃ X : Table (Node I R K) (d*Factor.copies F), Full D F X ∧
      ∀ j, X (test j) = amplify (Factor.copies F) (T j) := by
  let f := Factor.copies F
  let A := fun i => amplify f (P i)
  let B := fun j => amplify f (T j)
  choose M hm he using fun r => attach_pair (h.axes.proj _) (h.axes.proj _)
    (h.axes.orth _ _ (fun e => D.apart r (Option.some.inj e))) (h.field _) (h.field _)
    (h.arrows r) (h.coeff r) (by rw [h.size];exact hl)
  choose S hs using fun i => rank_pair (h.axes.proj (some i)) (h.axes.proj none)
    (h.axes.orth _ _ (by simp)) (h.field _) (h.field _) (by rw [h.size,h.size])
    (by rw [h.size];exact hl)
  choose N hn using fun j => rank_pair (h.proj j) (h.axes.proj none) (h.spare j)
    (h.columns _) (h.field _) (by rw [h.height,h.size]) (by rw [h.height];exact hl)
  let W := Sum.elim M (Sum.elim S N)
  have hw (l) : Linked F (Sum.elim A B (first D l)) (A (lastAxis D l)) (W l) := by
    rcases l with r|(i|j)
    · exact hm r
    · exact hs i
    · exact hn j
  obtain ⟨ha,hb⟩ := amplify_clique h.axes h.full f
  refine ⟨install A B W,install_full ha hb
    (fun i => Compiler.amplified_entries (h.field i) _)
    (fun j => Payment.amplify_proj (h.proj j) _)
    (fun j => Compiler.amplified_entries (h.columns j) _)
    hw ?_ ?_,fun _ => rfl⟩
  · intro i j e
    rw [← amplify_mul,h.support i j e,map_zero]
  · intro r σ j e
    change M r (out σ) * amplify (Factor.copies F) (T j) = 0
    rw [he,← amplify_mul,h.port r σ j e,map_zero]

end BoundaryDomains.Bounds.Panels
