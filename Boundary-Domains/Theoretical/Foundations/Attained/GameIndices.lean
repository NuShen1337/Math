import Statement.Foundations.Attained.OddTarget
import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # Row and answer indices are computable from the product label -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem game_edge (X Y : Graph) (i j : ℕ) :
    (gameGraph X Y).edge i j ↔ i < X.n*Y.n ∧ j < X.n*Y.n ∧
      ((i / Y.n = j / Y.n ∧ i % Y.n ≠ j % Y.n) ∨
        (X.edge (i / Y.n) (j / Y.n) ∧ ¬Y.edge (i % Y.n) (j % Y.n))) := by
  by_cases hi : i < X.n*Y.n
  · by_cases hj : j < X.n*Y.n
    · let u : Fin (X.n*Y.n) := ⟨i,hi⟩
      let v : Fin (X.n*Y.n) := ⟨j,hj⟩
      rw [Graph.edges (U := gameGraph X Y) hi hj,and_iff_right hi,and_iff_right hj]
      have hx := Graph.at_fin (U := X) u.divNat v.divNat
      have hy := Graph.at_fin (U := Y) u.modNat v.modNat
      change (u.divNat = v.divNat ∧ u.modNat ≠ v.modNat) ∨
        (X.G.Adj u.divNat v.divNat ∧ ¬Y.G.Adj u.modNat v.modNat) ↔ _
      rw [← hx,← hy,Fin.ext_iff,Ne,Fin.ext_iff]
      rfl
    · exact ⟨fun ⟨_,h,_⟩ => (hj h).elim,fun h => (hj h.2.1).elim⟩
  · exact ⟨fun ⟨h,_⟩ => (hi h).elim,fun h => (hi h.1).elim⟩

theorem game_run (Y : Graph) : Run Zero (fun X => gameGraph X Y) := by
  have hx : Run Zero (@Prod.fst Graph (ℕ × ℕ)) := Run.fst
  have hi : Run Zero (fun p : Graph × ℕ × ℕ => p.2.1) := Run.snd.left
  have hj : Run Zero (fun p : Graph × ℕ × ℕ => p.2.2) := Run.snd.right
  have hm : Run Zero (fun _ : Graph × ℕ × ℕ => Y.n) := Run.const _
  have hn := hx.order.nmul hm
  have hrow := hi.ndiv hm
  have hrow' := hj.ndiv hm
  have ha := hi.nmod hm
  have ha' := hj.nmod hm
  have he := ((hrow.neqNat hrow').and (ha.neqNat ha').not).or
    ((hx.edge hrow hrow').and ((Run.const Y).edge ha ha').not)
  exact Run.graph (Run.id.order.nmul (Run.const Y.n))
    (((hi.nlt hn).and ((hj.nlt hn).and he)).ext fun _ => (game_edge _ _ _ _).symm)

end BoundaryDomains.Attained
