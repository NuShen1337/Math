import Theoretical.Bounds.Profiles.SingleOrientation
import Paper.Bounds.Profiles.CloneLaw
import Paper.Foundations.GroupGraphs.UnitExample

/-! # The unit-gap graph with one representative per edge -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Matrix Plateau
open scoped Matrix Matrix.Norms.L2Operator Classical

theorem oriented_unit_graph :
    ∃ (B : ℕ) (V : Type) (_ : Fintype V) (G : SimpleGraph V) (E : V → V → Prop),
      3 ≤ B ∧ G.Connected ∧ Fintype.card V = 12*B-1 ∧
      (∀ u v, G.Adj u v ↔ E u v ∨ E v u) ∧ (∀ u v, E u v → ¬ E v u) ∧
      (edges E).card = G.edgeFinset.card ∧
      strict .complex E = (B:ℝ)-1 ∧ soft .complex E = (B:ℝ) := by
  obtain ⟨B,V,hV,G,hb,hc,hn,hg⟩ := RootTable.unit_example
  obtain ⟨E,h,ha⟩ := single_orientation G
  obtain ⟨hs,ht⟩ := single_endpoints h .complex
  obtain ⟨_,_,hs',ht',_⟩ := hg .complex
  exact ⟨B,V,hV,G,E,hb,hc,hn,h,ha,edge_count_once h ha,hs.trans hs',ht.trans ht'⟩

variable {V : Type*} [Fintype V] {E : V → V → Prop} {G : SimpleGraph V} {k : ℕ}

theorem oriented_copies (k : ℕ) (h : ∀ u v, G.Adj u v ↔ E u v ∨ E v u)
    (ha : ∀ u v, E u v → ¬ E v u) :
    ∃ H : SimpleGraph (V × Fin k),
      (∀ u v, H.Adj u v ↔ G.Adj u.1 v.1) ∧
      (∀ u v, H.Adj u v ↔ copiesOf E k u v ∨ copiesOf E k v u) ∧
      (∀ u v, copiesOf E k u v → ¬ copiesOf E k v u) ∧
      (edges (copiesOf E k)).card = H.edgeFinset.card := by
  let H : SimpleGraph (V × Fin k) :=
    { Adj := fun u v => G.Adj u.1 v.1
      symm := ⟨fun _ _ e => e.symm⟩
      loopless := ⟨fun v => G.loopless.irrefl v.1⟩ }
  have hp (u v) : H.Adj u v ↔ copiesOf E k u v ∨ copiesOf E k v u := h u.1 v.1
  have hn (u v) : copiesOf E k u v → ¬ copiesOf E k v u := ha u.1 v.1
  exact ⟨H,fun _ _ => Iff.rfl,hp,hn,edge_count_once hp hn⟩

theorem unit_copy_extrema {B : ℝ} (hk : 0 < k) (he : ∀ v, ¬ E v v)
    (hs : strict .complex E = B-1) (ht : soft .complex E = B) :
    let D := copiesOf E k
    strict .complex D = (k:ℝ)*B-k ∧ soft .complex D = (k:ℝ)*B ∧ gap D = k ∧
    ((k:ℝ)*B-k,0) ∈ region D ∧
    IsLeast ((fun x => (k:ℝ)*B - x.1 + x.2) '' region D) (k:ℝ) ∧
    IsLeast ((fun x => (k:ℝ)*B - x.1 + x.2) ''
      {x ∈ region D | x.1 = (k:ℝ)*B}) (topPrice D) ∧
    (k:ℝ)^2 ≤ topPrice D ∧ (1 < k → gap D < topPrice D) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hg : gap E = 1 := by rw [gap,ht,hs,sub_sub_cancel]
  let D := copiesOf E k
  have hs' : strict .complex D = (k:ℝ)*B-k := by
    change envelope .complex (copiesOf E k) 0 = _
    rw [copies_envelope _ _ le_rfl,← strict,hs,mul_sub,mul_one]
  have ht' : soft .complex D = (k:ℝ)*B := by
    change soft .complex (copiesOf E k) = _
    rw [copies_soft,ht]
  have hg' : gap D = k := by rw [gap,ht',hs',sub_sub_cancel]
  have hx := strict_member D
  have h₁ := (two_losses D).2.2
  have h₂ := top_face_minimum D
  rw [hs'] at hx
  rw [ht',hg'] at h₁
  rw [ht'] at h₂
  obtain ⟨hp,hb,hstrict⟩ := clone_law (k := k) he
  refine ⟨hs',ht',hg',hx,h₁,h₂,?_,hstrict (hg.symm ▸ zero_lt_one)⟩
  rw [hp]
  rw [hg] at hb
  exact le_mul_of_one_le_right (sq_nonneg _) hb

end BoundaryDomains.Bounds.Loss
