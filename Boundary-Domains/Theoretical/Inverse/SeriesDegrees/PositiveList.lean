import Statement.Inverse.SeriesDegrees.PositiveCode
import Theoretical.Foundations.EffectiveGraphs.GraphRun
import Theoretical.Foundations.Oracle.OracleSearch
import Theoretical.Foundations.OracleValues.ReadBasic

/-! # Finding a graph in an effective enumeration -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem positiveList_run : Run Zero positiveList := by
  have hu : Run Zero (read : ℕ → Graph) := Run.decode
  exact (hu.order.neqNat (.const 0)).ite (.const (Graph.empty 1)) hu

theorem positiveList_size : ∀ i, 0 < (positiveList i).n := by
  intro i
  unfold positiveList
  split
  · exact Nat.zero_lt_one
  · exact Nat.pos_of_ne_zero ‹_›

theorem positiveList_complete : ∀ G : Graph, 0 < G.n → ∃ i, positiveList i = G := by
  intro G hg
  obtain ⟨i,he⟩ := Alphabet.onto G
  exact ⟨i,by simp [positiveList,he,hg.ne']⟩

theorem locate_graph (hl : Run Zero L)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) :
    ∃ g : Graph → ℕ, Run Zero g ∧ ∀ G, 0 < Graph.n G → L (g G) = G := by
  have h : Computes Zero (fun x : Graph × ℕ => 0 < x.1.n → L x.2 = x.1) :=
    ((Run.const 0).nlt Run.fst.order).imp ((hl.comp Run.snd).geq Run.fst)
  apply h.select
  intro G
  by_cases hh : 0 < G.n
  · obtain ⟨i,he⟩ := hc G hh
    exact ⟨i,fun _ => he⟩
  · exact ⟨0,fun hp => (hh hp).elim⟩

end BoundaryDomains.Effective
