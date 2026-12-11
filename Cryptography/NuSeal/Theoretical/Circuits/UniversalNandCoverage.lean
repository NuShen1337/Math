import Theoretical.Circuits.UniversalNand

/-!
# Coverage and padding for the concrete universal NAND evaluator

Every ordinary finite NAND program with a designated output has a typed code.
Appending unused gates preserves its output, so a single public gate capacity
can serve every smaller program, without changing the common evaluator graph.
-/
namespace NuSeal.UniversalNand
open Compiler

def Code.append {n t : Nat} (c : Code n t) (left right : Fin (n + t)) : Code n (t + 1) where
  gate := Fin.lastCases (motive := fun j => Fin (n + j.val) × Fin (n + j.val))
    (left, right) c.gate
  output := c.output.castSucc

theorem Code.append_program {n t : Nat} (c : Code n t) (left right : Fin (n + t)) :
    (c.append left right).program = .step c.program left right := by
  rw [Code.program_eq_prefixProgram, Code.program_eq_prefixProgram]
  simp [append, prefixProgram]

@[simp] theorem Code.append_eval {n t : Nat} (c : Code n t) (left right : Fin (n + t))
    (x : Fin n → Bool) : (c.append left right).eval x = c.eval x := by
  change (c.append left right).program.eval x c.output.castSucc = c.program.eval x c.output
  rw [append_program]
  simp [NandProgram.eval]

/-- Add exactly k unused NAND slots, preserving the chosen output. -/
def Code.pad {n t : Nat} (c : Code n t) : (k : Nat) → Code n (t + k)
  | 0 => c
  | k + 1 => let prev := c.pad k; prev.append prev.output prev.output

@[simp] theorem Code.pad_eval {n t : Nat} (c : Code n t) (k : Nat) (x : Fin n → Bool) :
    (c.pad k).eval x = c.eval x := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [pad] using ih

/-- Convert the existing finite DAG syntax into the explicit typed code. -/
def Code.ofProgram {n m : Nat} (p : NandProgram n m) (output : Fin m) : Code n p.gates :=
  match p with
  | .inputs _ => ⟨fun j => Fin.elim0 j, output⟩
  | .step prev left right =>
    let c := Code.ofProgram prev left
    { gate := Fin.lastCases (motive := fun j => Fin (n + j.val) × Fin (n + j.val))
        (Fin.cast prev.wire_count left, Fin.cast prev.wire_count right) c.gate
      output := Fin.cast (by have := prev.wire_count; simp only [NandProgram.gates]; omega) output }

@[simp] theorem Code.ofProgram_output {n m : Nat} (p : NandProgram n m) (output : Fin m) :
    (Code.ofProgram p output).output = Fin.cast p.wire_count output := by
  cases p <;> rfl

theorem Code.ofProgram_prefix {n m : Nat} (p : NandProgram n m) (left right : Fin m)
    (output : Fin (m + 1)) :
    (Code.ofProgram (.step p left right) output).prefix = Code.ofProgram p left := by
  cases he : Code.ofProgram p left with
  | mk gate out =>
    simp only [Code.ofProgram, Code.prefix, Fin.lastCases_last, Fin.lastCases_castSucc]
    have ho := Code.ofProgram_output p left
    rw [he] at ho
    simp only at ho
    rw [he]
    simp only
    rw [ho]

theorem Code.ofProgram_program_step {n m : Nat} (p : NandProgram n m) (left right : Fin m)
    (output : Fin (m + 1)) :
    (Code.ofProgram (.step p left right) output).program =
      .step (Code.ofProgram p left).program (Fin.cast p.wire_count left) (Fin.cast p.wire_count right) := by
  change NandProgram.step (Code.ofProgram (.step p left right) output).prefix.program _ _ = _
  rw [ofProgram_prefix]
  simp [ofProgram]

/-- Every wire, including dead gates, is preserved by the code conversion. -/
theorem Code.ofProgram_eval_wire {n m : Nat} (p : NandProgram n m) (output i : Fin m)
    (x : Fin n → Bool) :
    (Code.ofProgram p output).program.eval x (Fin.cast p.wire_count i) = p.eval x i := by
  induction p with
  | inputs => rfl
  | @step m p left right ih =>
    rw [ofProgram_program_step]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have he : Fin.cast (NandProgram.step p left right).wire_count (Fin.last m) = Fin.last (n + p.gates) := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_last]
        exact p.wire_count
      rw [he]
      simp only [NandProgram.eval, Fin.lastCases_last]
      rw [ih left left, ih left right]
      exact Fin.lastCases_last
    · have he : Fin.cast (NandProgram.step p left right).wire_count j.castSucc =
          (Fin.cast p.wire_count j).castSucc := by apply Fin.ext; rfl
      rw [he]
      simp only [NandProgram.eval, Fin.lastCases_castSucc]
      exact ih left j

@[simp] theorem Code.ofProgram_eval {n m : Nat} (p : NandProgram n m) (output : Fin m)
    (x : Fin n → Bool) : (Code.ofProgram p output).eval x = p.eval x output := by
  rw [Code.eval, ofProgram_output]
  exact ofProgram_eval_wire p output output x

/-- Exact simulation for arbitrary existing NAND syntax, at any larger public
capacity. The descriptor alone changes with the source program. -/
theorem graph_padded_program_eval {n m : Nat} (p : NandProgram n m) (output : Fin m)
    (padding : Nat) (x : Fin n → Bool) :
    (graph n (p.gates + padding)).eval ((Code.ofProgram p output).pad padding).serialize.bits x =
      p.eval x output := by
  rw [graph_serialize_eval, Code.pad_eval, Code.ofProgram_eval]

/-- A single capacity-indexed topology serves all smaller finite NAND DAGs. -/
theorem graph_covers_bounded_program {n m : Nat} (capacity : Nat)
    (p : NandProgram n m) (output : Fin m) (h : p.gates ≤ capacity) :
    ∃ code : Fin (descriptionBits n capacity) → Bool,
      ∀ x : Fin n → Bool, (graph n capacity).eval code x = p.eval x output := by
  obtain ⟨padding, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨((Code.ofProgram p output).pad padding).serialize.bits,
    graph_padded_program_eval p output padding⟩

theorem Descriptor.ext {n t : Nat} {a b : Descriptor n t}
    (hl : a.left = b.left) (hr : a.right = b.right) (ho : a.output = b.output) : a = b := by
  cases a
  cases b
  simp_all

/-- The validity circuitry accepts exactly the stated serialization language. -/
theorem Descriptor.valid_iff_code {n t : Nat} (d : Descriptor n t) :
    d.valid = true ↔ ∃ c : Code n t, c.serialize = d := by
  classical
  constructor
  · intro hd
    have hd' : (List.finRange t).all (fun j => selectorValid (d.left j) (n + j.val) &&
        selectorValid (d.right j) (n + j.val)) = true ∧
        selectorValid d.output (wireCount n t) = true := by
      simpa only [Descriptor.valid, Bool.and_eq_true] using hd
    have hgate : ∀ j : Fin t,
        selectorValid (d.left j) (n + j.val) = true ∧
        selectorValid (d.right j) (n + j.val) = true := by
      have h := hd'.1
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Bool.and_eq_true] at h
      exact h
    have hl : ∀ j : Fin t, ∃ k : Fin (wireCount n t), k.val < n + j.val ∧ d.left j = oneHot k :=
      fun j => (selectorValid_iff _ _).mp (hgate j).1
    have hr : ∀ j : Fin t, ∃ k : Fin (wireCount n t), k.val < n + j.val ∧ d.right j = oneHot k :=
      fun j => (selectorValid_iff _ _).mp (hgate j).2
    have ho := (selectorValid_iff d.output (wireCount n t)).mp hd'.2
    choose l hll hle using hl
    choose r hrl hre using hr
    rcases ho with ⟨o, _, hoe⟩
    let c : Code n t := ⟨fun j => (⟨(l j).val, hll j⟩, ⟨(r j).val, hrl j⟩), o⟩
    refine ⟨c, Descriptor.ext ?_ ?_ ?_⟩
    · funext j i
      change oneHot (l j) i = d.left j i
      exact congrFun (hle j).symm i
    · funext j i
      change oneHot (r j) i = d.right j i
      exact congrFun (hre j).symm i
    · exact hoe.symm
  · rintro ⟨c, rfl⟩
    exact c.serialize_valid

/-- Descriptor bits affect only unit pins, never gates or the designated output. -/
theorem graph_common_topology (n t : Nat) (code other : Fin (descriptionBits n t) → Bool) :
    ((graph n t).pinned code).program = ((graph n t).pinned other).program ∧
      ((graph n t).pinned code).output = ((graph n t).pinned other).output := ⟨rfl, rfl⟩

/-- The original three-clause NAND compiler preserves the polynomial bound. -/
theorem common_clause_bound (n t : Nat) (code : Fin (descriptionBits n t) → Bool) :
    ((graph n t).pinned code).clauses.length ≤
      3 * (t * (6 * (n + t)^2 + 16 * (n + t) + 5) +
        (3 * (n + t)^2 + 8 * (n + t) + 4)) +
        (2 * t + 1) * (n + t) + 3 := by
  rw [EvaluatorGraph.common_clause_count]
  have hd := descriptionBits_polynomial n t
  have h := universalCircuit_gates n t
  change (universalCircuit n t).gates ≤ _ at h
  change 3 * (universalCircuit n t).gates + _ + 3 ≤ _
  omega

end NuSeal.UniversalNand
