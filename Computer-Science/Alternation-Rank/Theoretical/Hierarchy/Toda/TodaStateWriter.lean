import Theoretical.Hierarchy.Toda.TodaOutputPort
import Theoretical.Machines.Core.StateAccess
import Theoretical.Machines.Core.TransitionWriter

namespace NPOracle.TodaExistential.Timed.Verifier

open BitEmit BoundedTM2
attribute [local instance] stackEnum labelEnum regEnum symbolEnum labelEq regEq symbolEq

variable (V : Verifier)

def slots (m : Nat) := (enumerateBits V.tm.Γ V.tm.Λ V.tm.σ m).length

private theorem label_address (m : Nat) (l : Option V.tm.Λ) :
    (bitAddress (Γ := V.tm.Γ) (Λ := V.tm.Λ) (σ := V.tm.σ) (cap := m)
      (.inl l)).val = Enumeration.entries.idxOf l := by
  let f : Option V.tm.Λ → ConfigurationBit V.tm.Γ V.tm.Λ V.tm.σ m := Sum.inl
  have hit : f l ∈ Enumeration.entries.map f := List.mem_map.mpr ⟨l, Enumeration.complete _, rfl⟩
  simp only [bitAddress, enumerateBits]
  erw [List.idxOf_append_of_mem (List.mem_append_left _ hit), List.idxOf_append_of_mem hit]
  exact map_address f (fun _ _ e => Sum.inl.inj e) _ _

private theorem register_address (m : Nat) (v : V.tm.σ) :
    (bitAddress (Γ := V.tm.Γ) (Λ := V.tm.Λ) (σ := V.tm.σ) (cap := m)
      (.inr (.inl v))).val =
      (Enumeration.entries (A := Option V.tm.Λ)).length + Enumeration.entries.idxOf v := by
  let f : V.tm.σ → ConfigurationBit V.tm.Γ V.tm.Λ V.tm.σ m := Sum.inr ∘ Sum.inl
  have hit : f v ∈ Enumeration.entries.map f := List.mem_map.mpr ⟨v, Enumeration.complete _, rfl⟩
  have miss : f v ∉ (Enumeration.entries (A := Option V.tm.Λ)).map Sum.inl := by simp [f]
  simp only [bitAddress, enumerateBits]
  erw [List.idxOf_append_of_mem (List.mem_append_right _ hit), List.idxOf_append_of_notMem miss, List.length_map]
  exact congrArg (_ + ·) (map_address f (fun _ _ e => Sum.inl.inj (Sum.inr.inj e)) _ _)

variable {A : Type} {s fixed : A → List Bool} {cap base index n ticks : A → Nat}

theorem slots_count (hc : Counts s cap) : Counts s (fun a => V.slots (cap a)) := by
  have h := (Counts.constant s V.cellBase).add (hc.mul (Counts.constant s V.cellFactor))
  exact h.eq fun _ => by simp only [slots, enumerate_bits_length, cellBase, cellFactor]

theorem input_writer (hc : Counts s cap) (hb : Counts s base) :
    StateWriter s base (fun a => stateInputs (Γ := V.tm.Γ) (Λ := V.tm.Λ) (σ := V.tm.σ) (cap a)) := by
  constructor
  · intro l
    apply Form.input hb
    simp only [label_address]
    exact Counts.constant _ _
  · intro v
    apply Form.input hb
    simp only [register_address]
    exact Counts.constant _ _
  · intro k i hi z
    apply Form.input hb
    obtain ⟨a,b,c,h⟩ := V.cell_address k z
    simp only [h]
    exact ((Counts.constant s a).add (hc.mul (Counts.constant _ b))).add (hi.mul (Counts.constant _ c))

private theorem literal_test (ht : Tests s (fun a => (fixed a)[index a]?.getD false))
    (z : Option (V.tm.Γ V.tm.k₀)) :
    Form s (fun _ => 0) (fun a => (UnboundedFormula.literal
      (decide (some (V.input.symm ((fixed a)[index a]?.getD false)) = z)) :
      UnboundedFormula (Fin (n a)))) := by
  let f (b : Bool) := decide (some (V.input.symm b) = z)
  have h := Form.branch ht (Form.literal (n := n) (base := fun _ => 0) (f true))
    (Form.literal (f false))
  unfold Form at h ⊢
  exact h.eq fun a => by cases e : (fixed a)[index a]?.getD false <;> simp [e,f]

private theorem cell_writer (hw : Writes s fixed) (hn : Counts s n) (hi : Counts s index)
    (z : Option (V.tm.Γ V.tm.k₀)) :
    Form s (fun _ => 0) (fun a => V.inputCell (fixed a) (n a) (index a) z) := by
  have hj := hi.sub hw.length
  let good (a : A) := index a - (fixed a).length < n a
  let port (a : Subtype good) : Fin (n a.val) := ⟨_, a.property⟩
  have inp := Form.input (Counts.constant (fun a : Subtype good => s a.val) 0) port
    (hj.reindex Subtype.val)
  have sel := inp.select (Form.literal (decide (some (V.input.symm true) = z)))
    (Form.literal (decide (some (V.input.symm false) = z)))
  obtain ⟨G,hG⟩ := sel
  have h := Writes.branch (hi.lt hw.length) (V.literal_test (n := n) (hw.bit hi) z)
    (Writes.branch (hj.lt hn) (Writes.from_function (show Computes G.generate from ⟨G,rfl⟩) s)
      (Writes.fixed _ [false,false,decide (none = z)]))
  unfold Form
  refine h.eq fun a => ?_
  simp only [inputCell, decide_eq_true_eq]
  split
  · rename_i he
    rw [List.getElem?_eq_getElem he]
    rfl
  · split
    · rename_i he
      exact hG ⟨a, he⟩
    · rfl

theorem initial_writer (hw : Writes s fixed) (hn : Counts s n) (ticks : A → Nat) :
    StateWriter s (fun _ => 0) (fun a => V.initial (fixed a) (n a) (ticks a)) := by
  refine ⟨fun _ => Form.literal _, fun _ => Form.literal _, ?_⟩
  intro k i hi z
  by_cases e : k = V.tm.k₀
  · subst k
    simp only [initial, dite_true]
    exact V.cell_writer hw hn hi z
  · simp only [initial, e, dite_false]
    exact Form.literal _

end NPOracle.TodaExistential.Timed.Verifier
