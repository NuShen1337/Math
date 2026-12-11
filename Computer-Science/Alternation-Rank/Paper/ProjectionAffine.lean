import Theoretical.Machines.BitOracle.BitChecks
import Complexitylib.Classes.Randomized.Hashing.Affine.Defs

namespace NPOracle.ProjectionBucket

open BitEmit BatchAdvice Complexity.PairwiseIndependentHash

private theorem parity_sum {n : Nat} (b : Transcript n) :
    (countBits b % 2 == 1) = ∑ i, b i := by
  induction n with
  | zero => simp [countBits]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,← ih,Bool.add_eq_xor]
    simp only [countBits,List.sum_ofFn,Fin.sum_univ_castSucc]
    generalize (∑ i : Fin n, if b i.castSucc then 1 else 0 : Nat) = k
    cases b (Fin.last n) <;> simp
    apply Bool.eq_iff_iff.mpr
    simp
    omega

variable {A : Type} {s : A → List Bool} {n m : A → Nat}
  {seed : ∀ a, Transcript (affineSeedWidth (n a) (m a))}
  {x : ∀ a, Transcript (n a)}

theorem affine_row (hn : Counts s n)
    (hs : Writes s (fun a => List.ofFn (seed a)))
    (hx : Writes s (fun a => List.ofFn (x a)))
    (i : ∀ a, Fin (m a)) (hi : Counts s (fun a => (i a).val)) :
    Tests s (fun a => affineEval (seed a) (x a) (i a)) := by
  let width := fun a => n a + 1
  have hw : Counts s width := hn.add (Counts.constant _ 1)
  have row := Writes.subrow (m := m) (bits := seed) hw hs i hi
  have aug : Writes s (fun a => List.ofFn (affineAugment (x a))) := by
    refine (hx.append (Writes.fixed _ [true])).eq fun a => ?_
    rw [List.ofFn_succ']
    simp [affineAugment]
  have coeff := Tests.digit (f := fun z : Rows width => affineRows (seed z.1) (i z.1))
    (row.row width) (fun z => z.2) (Counts.column s width)
  have input := Tests.digit (f := fun z : Rows width => affineAugment (x z.1))
    (aug.row width) (fun z => z.2) (Counts.column s width)
  have total := hw.bits (fun a j => affineRows (seed a) (i a) j * affineAugment (x a) j)
    (coeff.and input)
  exact ((total.mod (Counts.constant _ 2)).equal (Counts.constant _ 1)).same fun a =>
    parity_sum (fun j => affineRows (seed a) (i a) j * affineAugment (x a) j)

theorem affine_zero (hn : Counts s n) (hm : Counts s m)
    (hs : Writes s (fun a => List.ofFn (seed a)))
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Checks s (fun a => affineEval (seed a) (x a) = fun _ => false) := by
  have bit := affine_row (seed := fun z : Rows m => seed z.1) (x := fun z => x z.1)
    (hn.row m) (hs.row m) (hx.row m) (fun z => z.2) (Counts.column s m)
  refine (Tests.every hm (fun a i => !(affineEval (seed a) (x a) i)) bit.not).check fun a => ?_
  simp [funext_iff]

end NPOracle.ProjectionBucket
