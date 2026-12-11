import Paper.ComponentGridValue
import Paper.FlipCountModel

open scoped BigOperators

namespace NPOracle

namespace TreeInterleave

variable {I : Type} [DecidableEq I]

structure State (I : Type) where
  cursor : I → Nat
  enabled : Bool
  requires : Finset I

def Below (s t : State I) : Prop :=
  (∀ i, s.cursor i ≤ t.cursor i) ∧ (s.enabled = true → t.enabled = true) ∧ t.requires ⊆ s.requires

def cap (descents : I → Nat) (j : I) : Nat := 2 * descents j + 1

def rootLiteral (negative : I → Bool) (descents : I → Nat) (cursor : I → Nat) (j : I) : Bool :=
  Bool.xor (min (cursor j) (cap descents j) % 2 == 1) (negative j)

noncomputable def output (negative : I → Bool) (descents : I → Nat) (s : State I) : Bool :=
  s.enabled && @decide (∀ i ∈ s.requires, rootLiteral negative descents s.cursor i = true)
    (Classical.propDecidable _)

variable [Fintype I]

def start : State I := ⟨fun _ => 0, false, Finset.univ⟩

private def initial (negative : I → Bool) (j : I) : Nat := if negative j then 0 else 1

private def park (negative : I → Bool) (descents : I → Nat) (processed : Finset I) : State I where
  cursor := fun j => if j ∈ processed then cap descents j else initial negative j
  enabled := true
  requires := Finset.univ.filter fun j => negative j = false ∨ j ∉ processed

private theorem park_literal (negative : I → Bool) (descents : I → Nat) (p : Finset I)
    {j : I} (hj : j ∈ (park negative descents p).requires) :
    rootLiteral negative descents (park negative descents p).cursor j = true := by
  have ha : 1 ≤ cap descents j := by unfold cap; omega
  have hcap : cap descents j % 2 = 1 := by unfold cap; omega
  have hm : negative j = false ∨ j ∉ p := (Finset.mem_filter.mp hj).2
  rcases hm with hn | hn
  · by_cases hp : j ∈ p <;> simp [rootLiteral, park, initial, hn, hp, hcap, ha]
  · cases he : negative j <;> simp [rootLiteral, park, initial, he, hn, ha]

private theorem park_true (negative : I → Bool) (descents : I → Nat) (p : Finset I) :
    output negative descents (park negative descents p) = true := by
  unfold output
  exact @decide_eq_true _ (Classical.propDecidable _) (fun _ hj => park_literal negative descents p hj)

private def stage (negative : I → Bool) (descents : I → Nat) (p : Finset I) (j : I) (k : Nat) :
    State I :=
  { park negative descents p with cursor := Function.update (park negative descents p).cursor j k }

private theorem stage_truth (negative : I → Bool) (descents : I → Nat)
    (p : Finset I) {j : I} (hj : j ∉ p) {k : Nat} (hk : k ≤ cap descents j) :
    output negative descents (stage negative descents p j k) =
      Bool.xor (k % 2 == 1) (negative j) := by
  have hu : j ∈ (park negative descents p).requires := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hj⟩
  have at_j : rootLiteral negative descents (stage negative descents p j k).cursor j =
      Bool.xor (k % 2 == 1) (negative j) := by
    simp [rootLiteral, stage, Nat.min_eq_left hk]
  apply Bool.eq_iff_iff.mpr
  change (@decide _ (Classical.propDecidable (∀ i ∈ (park negative descents p).requires,
    rootLiteral negative descents (stage negative descents p j k).cursor i = true)) = true) ↔ _
  constructor
  · intro h
    have hh : ∀ i ∈ (park negative descents p).requires,
        rootLiteral negative descents (stage negative descents p j k).cursor i = true :=
      @of_decide_eq_true _ (Classical.propDecidable _) h
    have he := hh j hu
    rw [at_j] at he
    exact he
  · intro h
    refine @decide_eq_true _ (Classical.propDecidable _) ?_
    intro i hi
    by_cases he : i = j
    · subst i
      exact at_j.trans h
    · simpa only [rootLiteral, stage, Function.update_of_ne he] using park_literal negative descents p hi

private theorem stage_initial (negative : I → Bool) (descents : I → Nat)
    (p : Finset I) {j : I} (hj : j ∉ p) :
    stage negative descents p j (initial negative j) = park negative descents p := by
  have h : (park negative descents p).cursor j = initial negative j := by simp [park, hj]
  nth_rw 1 [← h]
  unfold stage
  rw [Function.update_eq_self]

private theorem stages_ordered (negative : I → Bool) (descents : I → Nat)
    (p : Finset I) (j : I) {k l : Nat} (h : k ≤ l) :
    Below (stage negative descents p j k) (stage negative descents p j l) := by
  refine ⟨?_, fun h => h, Finset.Subset.refl _⟩
  intro i
  by_cases he : i = j
  · subst i
    simpa [stage] using h
  · simp [stage, he]

private theorem stages_path (negative : I → Bool) (descents : I → Nat)
    (p : Finset I) {j : I} (hj : j ∉ p) (m : Nat) (hm : initial negative j + m ≤ cap descents j) :
    ChangePath Below (output negative descents) (park negative descents p)
      (stage negative descents p j (initial negative j + m)) m := by
  induction m with
  | zero =>
    rw [Nat.add_zero, stage_initial negative descents p hj]
    exact .nil _
  | succ m ih =>
    let c := initial negative j + m
    have hc : c ≤ cap descents j := by dsimp [c]; omega
    have hd : c + 1 ≤ cap descents j := hm
    have hstep := (ih hc).snoc (stages_ordered negative descents p j (Nat.le_succ c))
    have hflip : output negative descents (stage negative descents p j c) ≠
        output negative descents (stage negative descents p j (c + 1)) := by
      rw [stage_truth negative descents p hj hc, stage_truth negative descents p hj hd]
      have hp : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hp with h | h
      · have h' : (c + 1) % 2 = 1 := by omega
        cases negative j <;> simp [h, h']
      · have h' : (c + 1) % 2 = 0 := by omega
        cases negative j <;> simp [h, h']
    rwa [bitChange, ite_eq_right hflip] at hstep

private theorem stage_next_park (negative : I → Bool) (descents : I → Nat)
    (p : Finset I) (j : I) :
    Below (stage negative descents p j (cap descents j)) (park negative descents (insert j p)) := by
  refine ⟨?_, fun h => h, ?_⟩
  · intro i
    by_cases he : i = j
    · subst i
      simp [stage, park]
    · simp [stage, park, he]
  · intro i hi
    apply Finset.mem_filter.mpr
    have ha : negative i = false ∨ i ∉ insert j p := (Finset.mem_filter.mp hi).2
    exact ⟨Finset.mem_univ _, ha.imp id (fun hn h => hn (Finset.mem_insert_of_mem h))⟩

private theorem one_subtree_path (negative : I → Bool) (descents : I → Nat)
    (p : Finset I) {j : I} (hj : j ∉ p) :
    ChangePath Below (output negative descents) (park negative descents p)
      (park negative descents (insert j p)) (2 * (descents j + bitValue (negative j))) := by
  have hb : initial negative j ≤ cap descents j := by
    unfold initial cap
    split <;> omega
  let m := cap descents j - initial negative j
  have hm : initial negative j + m = cap descents j := by dsimp [m]; omega
  have hpath := stages_path negative descents p hj m hm.le
  rw [hm] at hpath
  have ha := hpath.snoc (stage_next_park negative descents p j)
  have hcap : cap descents j % 2 = 1 := by unfold cap; omega
  have hcost : m + bitChange
        (output negative descents (stage negative descents p j (cap descents j)))
        (output negative descents (park negative descents (insert j p))) =
      2 * (descents j + bitValue (negative j)) := by
    rw [stage_truth negative descents p hj (Nat.le_refl _), hcap, park_true]
    cases h : negative j <;> simp [m, initial, cap, h, bitChange, bitValue]
    omega
  exact hcost ▸ ha

theorem in_tree_interleaving (negative : I → Bool) (descents : I → Nat) :
    ∃ finish, ChangePath Below (output negative descents) start finish
      (2 * (∑ j, (descents j + bitValue (negative j))) + 1) := by
  have hp (p : Finset I) : ChangePath Below (output negative descents)
      (park negative descents ∅) (park negative descents p)
      (2 * (∑ j ∈ p, (descents j + bitValue (negative j)))) := by
    induction p using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Nat.mul_zero]; exact .nil _
    | insert j s hjs ih =>
      have ha := ih.append (one_subtree_path negative descents s hjs)
      rw [Finset.sum_insert hjs, Nat.mul_add, Nat.add_comm]
      exact ha
  let paused := { park negative descents ∅ with enabled := false }
  have h₁ : Below (start : State I) paused := by
    exact ⟨fun _ => Nat.zero_le _, fun h => Bool.noConfusion h, Finset.subset_univ _⟩
  have h₂ : Below paused (park negative descents ∅) :=
    ⟨fun _ => Nat.le_refl _, fun _ => rfl, Finset.Subset.refl _⟩
  have ha := (ChangePath.nil (step := Below) (output := output negative descents) start).snoc h₁
  have ha' : ChangePath Below (output negative descents) start paused 0 := ha
  have hb := ha'.snoc h₂
  have hb' : ChangePath Below (output negative descents) start (park negative descents ∅) 1 := by
    rw [show output negative descents paused = false from rfl, park_true] at hb
    exact hb
  exact ⟨_, by simpa only [Nat.add_comm] using hb'.append (hp Finset.univ)⟩

end TreeInterleave

end NPOracle
