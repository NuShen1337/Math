import Theoretical.Machines.BitOracle.BitWriterIndex
import Complexitylib.Classes.Randomized.ApproximateCounting.Relative.Defs

namespace NPOracle.ProjectionBucket

open BitEmit Complexity Complexity.ApproximateCounting
open Complexity.ApproximateCounting.Relative Complexity.PairwiseIndependentHash

variable {X : Type} {s : X → List Bool} {n p f m e : X → Nat}

theorem copies_clock (hp : Counts s p) :
    Counts s (fun x => relativeCopies (p x)) :=
  (Counts.constant s 8).mul hp

theorem powered_clock (hn : Counts s n) (hp : Counts s p) :
    Counts s (fun x => poweredWidth (n x) (p x)) :=
  (copies_clock hp).mul hn

theorem error_clock (hn : Counts s n) (hp : Counts s p) (hf : Counts s f) :
    Counts s (fun x => errorBits (n x) (p x) (f x)) :=
  ((powered_clock hn hp).add (Counts.constant s 2)).add hf

theorem affine_clock (hn : Counts s n) (hm : Counts s m) :
    Counts s (fun x => affineSeedWidth (n x) (m x)) :=
  hm.mul (hn.add (Counts.constant s 1))

theorem repeats_clock (he : Counts s e) :
    Counts s (fun x => 12 * e x + 1) :=
  ((Counts.constant s 12).mul he).add (Counts.constant s 1)

theorem level_clock (hn : Counts s n) (he : Counts s e)
    (i : ∀ x, Weak.Level (n x)) (hi : Counts s (fun x => (i x).val)) :
    Counts s (fun x => Weak.levelSeedWidth (n x) (e x) (i x)) :=
  (repeats_clock he).mul (affine_clock hn hi)

/-- The row index supplies the hash width, so the flat seed needs no padding. -/
theorem hashing_clock (hn : Counts s n) (he : Counts s e) :
    Counts s (fun x => Weak.hashingSeedWidth (n x) (e x)) := by
  let k := fun x => n x + 4
  exact (hn.add (Counts.constant s 4)).sum (fun x => Weak.levelSeedWidth (n x) (e x))
    (level_clock (hn.row k) (he.row k) (fun z => z.2) (Counts.column s k))

theorem seed_clock (hn : Counts s n) (hp : Counts s p) (hf : Counts s f) :
    Counts s (fun x => seedWidth (n x) (p x) (f x)) :=
  hashing_clock (powered_clock hn hp) (error_clock hn hp hf)

/-- One occupancy question for every level and repetition, including width zero. -/
theorem probes_clock (hn : Counts s n) (hp : Counts s p) (hf : Counts s f) :
    Counts s (fun x => (poweredWidth (n x) (p x) + 4) *
      (12 * errorBits (n x) (p x) (f x) + 1)) :=
  ((powered_clock hn hp).add (Counts.constant s 4)).mul (repeats_clock (error_clock hn hp hf))

end NPOracle.ProjectionBucket
