import Theoretical.Circuits.NandArithmetic
import MathlibImports

/-! # Explicit polynomial-size two-part partition gadget

This is the elementary small-subfamily set-system ingredient used in the
Lund--Yannakakis/BGLR route from low-error projection tests to set cover.
It is an independent construction: points are subsets of [m] of size at most L.
For each i the two parts are membership and nonmembership in i. A cover by at
most L parts must include both parts of one partition. The full universe has
at most (L+1)(m+1)^L points, polynomial for fixed L.

No PCP, hardness, low-error verifier, or source-map correctness is assumed.
This constituent does not supply those missing parts of the reduction.
-/
namespace NuSeal.Exploration.SmallPartitionSystem
open scoped BigOperators

/-- Enumerate only small subsets, by their cardinalities. -/
def points (m L : Nat) : Finset (Finset (Fin m)) :=
  (Finset.range (L+1)).biUnion (fun n => (Finset.univ : Finset (Fin m)).powersetCard n)

theorem mem_points_iff {m L : Nat} (s : Finset (Fin m)) : s ∈ points m L ↔ s.card≤L := by
  simp only [points, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨n,hn,he⟩
    omega
  · intro h
    exact ⟨s.card,by omega,rfl⟩

@[simp] theorem empty_mem_points (m L : Nat) : ∅ ∈ points m L := by
  rw [mem_points_iff]
  simp

/-- A column is one of the two parts of partition i. -/
def part {m : Nat} (s : Finset (Fin m)) (column : Fin m × Bool) : Bool :=
  decide (column.1∈s) == column.2

@[simp] theorem part_eq_true {m : Nat} (s : Finset (Fin m)) (i : Fin m) (b : Bool) :
    part s (i,b) = true ↔ decide (i∈s) = b := by simp [part]

/-- Each pair is an exact partition, not just a covering pair. -/
theorem exactly_one_part {m : Nat} (s : Finset (Fin m)) (i : Fin m) :
    ∃! b : Bool, part s (i,b) = true := by
  refine ⟨decide (i∈s),by simp,?_⟩
  intro b hb
  exact ((part_eq_true s i b).mp hb).symm

/-- A subset point that avoids every selected false part. -/
def separatingPoint {m : Nat} (F : Finset (Fin m × Bool)) : Finset (Fin m) :=
  (F.filter (fun c => c.2=false)).image Prod.fst

@[simp] theorem mem_separatingPoint {m : Nat} (F : Finset (Fin m × Bool)) (i : Fin m) :
    i∈separatingPoint F ↔ (i,false)∈F := by
  simp only [separatingPoint,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨j,b⟩,⟨hmem,hb⟩,he⟩
    simp only at hb he
    subst j
    subst b
    exact hmem
  · intro hi
    exact ⟨(i,false),⟨hi,rfl⟩,rfl⟩

theorem separatingPoint_card {m : Nat} (F : Finset (Fin m × Bool)) :
    (separatingPoint F).card≤F.card :=
  (Finset.card_image_le).trans (Finset.card_filter_le _ _)

/-- A complete partition is the only possible small-cover obstruction. -/
def HasComplementaryPair {m : Nat} (F : Finset (Fin m × Bool)) : Prop :=
  ∃ i, (i,false)∈F ∧ (i,true)∈F

theorem separatingPoint_avoids {m : Nat} (F : Finset (Fin m × Bool))
    (hF : ¬HasComplementaryPair F) (c : Fin m × Bool) (hc : c∈F) :
    part (separatingPoint F) c = false := by
  obtain ⟨i,b⟩ := c
  cases b
  · have hi : i∈separatingPoint F := (mem_separatingPoint F i).mpr hc
    simp [part,hi]
  · have hi : i∉separatingPoint F := by
      intro hi
      exact hF ⟨i,(mem_separatingPoint F i).mp hi,hc⟩
    simp [part,hi]

/-- The explicit separator belongs to the small universe; no probabilistic
method or unconstructed set-system existence theorem is used. -/
theorem small_subfamily_not_cover {m L : Nat} (F : Finset (Fin m × Bool))
    (hcard : F.card≤L) (hF : ¬HasComplementaryPair F) :
    ∃ s∈points m L, ∀ c∈F, part s c = false := by
  refine ⟨separatingPoint F,(mem_points_iff _).mpr ((separatingPoint_card F).trans hcard),?_⟩
  exact fun c hc => separatingPoint_avoids F hF c hc

/-- The exact local soundness certificate needed by a set-cover reduction. -/
theorem small_cover_contains_pair {m L : Nat} (F : Finset (Fin m × Bool))
    (hcard : F.card≤L)
    (hcover : ∀ s∈points m L, ∃ c∈F, part s c = true) :
    HasComplementaryPair F := by
  by_contra hF
  obtain ⟨s,hs,havoid⟩ := small_subfamily_not_cover F hcard hF
  obtain ⟨c,hc,hit⟩ := hcover s hs
  rw [havoid c hc] at hit
  contradiction

/-- Measured universe bound, with a fixed exponent L and no hidden constant. -/
theorem points_card_le (m L : Nat) :
    (points m L).card ≤ (L+1)*(m+1)^L := by
  calc
    (points m L).card ≤ ∑ n∈Finset.range (L+1),
        ((Finset.univ : Finset (Fin m)).powersetCard n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n∈Finset.range (L+1), (m+1)^L := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      exact (Nat.choose_le_pow m n).trans
        ((Nat.pow_le_pow_left (by omega : m≤m+1) n).trans
          (Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hn; omega)))
    _ = (L+1)*(m+1)^L := by simp

theorem points_polynomial (L : Nat) :
    ∃ C d, ∀ m, (points m L).card≤C*(m+1)^d :=
  ⟨L+1,L,fun m => points_card_le m L⟩

/-- One input bit represents point membership in partition i. Each part's
actual NAND membership test needs at most one gate. -/
def partCircuit {m : Nat} (i : Fin m) (b : Bool) : NandArithmetic.Circuit m 1 :=
  if b then NandArithmetic.Circuit.select (fun _ => i)
  else NandArithmetic.Circuit.not.relabel (fun _ => i)

theorem partCircuit_eval {m : Nat} (s : Finset (Fin m)) (i : Fin m) (b : Bool) :
    (partCircuit i b).eval (fun j => decide (j∈s)) 0 = part s (i,b) := by
  cases b <;> simp [partCircuit,part]

theorem partCircuit_gates_le {m : Nat} (i : Fin m) (b : Bool) :
    (partCircuit i b).gates≤1 := by cases b <;> simp [partCircuit]

end NuSeal.Exploration.SmallPartitionSystem

#print axioms NuSeal.Exploration.SmallPartitionSystem.small_cover_contains_pair
#print axioms NuSeal.Exploration.SmallPartitionSystem.points_card_le
#print axioms NuSeal.Exploration.SmallPartitionSystem.partCircuit_eval
