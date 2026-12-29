import Paper.Foundations.EffectiveCuts.NumericSource
import Paper.Foundations.EffectiveCuts.ReverseMachine

/-! # Exact connected outputs for opposite zero and unit signals -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.forward (U : UnitGraph) (T : Graph) (m : ℕ) (hp : 0 < m)
    (hm : T.a ≤ m) :
    let Y := U.branch T 1 (m+U.cap-1)
    Y.G.Connected ∧ Y.v = max 0 (1 - ((m:ℝ) - T.a)) := by
  have hb := U.values.1
  have hM : 1 ≤ m+U.cap-1 := by omega
  have he : ((m+U.cap-1:ℕ):ℝ) = (m:ℝ)+U.cap-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have hx : strict .complex T.G.Adj + (1:ℕ)*((U.cap:ℝ)-1) ≤ ((m+U.cap-1:ℕ):ℝ) := by
    rw [he,Nat.cast_one]
    change T.A + _ ≤ _
    linarith [T.le_soft]
  obtain ⟨hc,_,hg⟩ := Clip.independent_branch U.values le_rfl hM hx
  rw [U.label_branch]
  refine ⟨(label_connected _ _).mpr hc,?_⟩
  unfold Graph.v Clip.gap
  rw [label_strict,label_soft]
  refine hg.trans ?_
  rw [he,Nat.cast_one]
  unfold Graph.a
  congr 1
  ring

theorem UnitGraph.opposites (U : UnitGraph) (h : MIPHalting) :
    ∃ Y Z : ℕ → Graph, Run Zero Y ∧ Run Zero Z ∧
      ∀ e, (Y e).G.Connected ∧ (Z e).G.Connected ∧
        (Halt e → (Y e).v = 1 ∧ (Z e).v = 0) ∧
        (¬Halt e → (Y e).v = 0 ∧ (Z e).v = 1) := by
  obtain ⟨F,hu,he⟩ := h.doubled
  have hm := (hu.count.nadd (.const U.cap)).nsub (.const 1)
  refine ⟨_,_,hu.graph.branch (.const 1) hm U,hu.graph.reverse hu.count U,fun e => ?_⟩
  obtain ⟨hp,hl,hy,hn⟩ := he e
  obtain ⟨hc,hY⟩ := U.forward _ _ hp hl
  obtain ⟨hd,_,hZ⟩ := U.reversed _ _ hl
  refine ⟨hc,hd,fun hh => ?_,fun hh => ?_⟩
  · rw [hY,hZ,(hy hh).1,(hy hh).2]
    norm_num
  · have hf := hn hh
    have ho := (F.table e).le_soft
    rw [hY,hZ,max_eq_left (by linarith),min_eq_left (by linarith)]
    exact ⟨rfl,rfl⟩

end BoundaryDomains.Effective
