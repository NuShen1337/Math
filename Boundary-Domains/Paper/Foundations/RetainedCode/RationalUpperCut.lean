import Paper.Foundations.EffectiveCuts.RealClip
import Theoretical.Foundations.EffectiveCuts.BranchRuns

/-! # A rational upper cut as integer equality on a graph with known strict values -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}

theorem Run.upper_problem {T : A → Graph} {p b : A → ℕ}
    (ht : Run X T) (hp : Run X p) (hb : Run X b) (U : UnitGraph) :
    let k a := max 1 (b a * (T a).n - p a)
    let N a := p a + k a * U.cap
    Run X k ∧ Run X N ∧ Run X (fun a => U.branch ((T a).copies (b a)) (k a) (N a)) := by
  have hk := (Run.const 1).nmax ((hb.nmul ht.order).nsub hp)
  have hn := hp.nadd (hk.nmul (.const U.cap))
  exact ⟨hk,hn,(ht.copies hb).branch hk hn U⟩

theorem UnitGraph.upper_problem (U : UnitGraph) (T : Graph) (p b : ℕ) (hb : 0 < b) :
    let k := max 1 (b*T.n-p)
    let N := p+k*U.cap
    let Y := U.branch (T.copies b) k N
    Y.G.Connected ∧ Clip.plateau Y.G N ∧ Y.A = N ∧
      Y.v = max 0 ((b:ℝ)*T.a-p) ∧
      (T.a ≤ ((p:ℚ)/b:ℚ) ↔ Y.v = 0) ∧ (Y.v = 0 ↔ Y.a = N) := by
  intro k N Y
  have hk : 0 < k := Nat.one_pos.trans_le (le_max_left _ _)
  have hu := U.values.1
  have hn : 0 < N := Nat.add_pos_right _ (Nat.mul_pos hk hu)
  have hs : (T.copies b).n + k*(U.cap-1) ≤ N := by
    change b*T.n + _ ≤ p+k*U.cap
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left k hu
    unfold k at *
    omega
  obtain ⟨hc,hp,ha,hv⟩ := U.branch_formula (T.copies b) hk hn hs
  have he : Y.v = max 0 ((b:ℝ)*T.a-p) := by
    rw [hv,Graph.copies_soft]
    congr 1
    unfold N
    push_cast
    ring
  refine ⟨hc,hp,ha,he,?_,?_⟩
  · rw [he,max_eq_left_iff,sub_nonpos]
    push_cast
    rw [le_div_iff₀ (by positivity : 0 < (b:ℝ)),mul_comm]
  · change Y.a - Y.A = 0 ↔ Y.a = _
    exact sub_eq_zero.trans (by rw [ha])

end BoundaryDomains.Effective
