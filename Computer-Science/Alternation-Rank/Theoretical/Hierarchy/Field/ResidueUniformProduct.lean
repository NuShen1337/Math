import Theoretical.Hierarchy.Field.ResidueUniformBit

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

variable {A : Type} {s : A → List Bool} {m n k : A → Nat}
  {u : ∀ a, Coefficients (n a)} {v : ∀ a, Coefficients (m a)}

theorem all_range (hn : Counts s n) (f : A → Nat → Bool)
    (hf : Tests (rowInput s n) (fun v => f v.1 v.2.val)) :
    Tests s (fun a => (List.range (n a)).all (f a)) := by
  refine (Tests.every hn (fun a i => f a i.val) hf).same fun a => Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.isLt⟩

theorem all_coeffs (hn : Counts s (fun a => 2^n a)) (f : ∀ a, Coefficients (n a) → Bool)
    (hf : Tests (rowInput s (fun a => 2^n a)) (fun v => f v.1 (entry _ v.2.val))) :
    Tests s (fun a => (coefficientVectors (n a)).all (f a)) := by
  refine (all_range hn (fun a i => f a (entry _ i)) hf).same fun a => ?_
  rw [order,List.all_map]
  rfl

theorem convolution (hn : Counts s n) (hm : Counts s m)
    (hu : Writes s (fun a => coeffs (u a))) (hv : Writes s (fun a => coeffs (v a)))
    (hk : Counts s k) :
    Tests s (fun a => coefficientCode (convolutionCoeff (u a) (v a) (k a))) := by
  let r := fun a => k a+1
  have i := Counts.column s r
  have j := (hk.row r).sub i
  exact sum_writer (hk.add (Counts.constant _ 1))
    (fun a l => encodedCoeff (u a) l * encodedCoeff (v a) (k a - l.val))
    (times (read_monic (hn.row r) (hu.row r) i) (read_monic (hm.row r) (hv.row r) j))

theorem product {b : ∀ a, Coefficients (n a)}
    (hu : Writes s (fun a => coeffs (u a))) (hb : Writes s (fun a => coeffs (b a)))
    (hk : Counts s k) :
    Tests s (fun a => coefficientCode (productCoeff (u a) (b a) (k a))) := by
  let r := fun a => k a+1
  have i := Counts.column s r
  have j := (hk.row r).sub i
  exact sum_writer (hk.add (Counts.constant _ 1))
    (fun a l => lowerCoeff (u a) l * lowerCoeff (b a) (k a - l.val))
    (times (read_low (hu.row r) i) (read_low (hb.row r) j))

theorem matches_writer {d : A → Nat} {b : ∀ a, Coefficients (d a)}
    (hd : Counts s d) (hb : Writes s (fun a => coeffs (b a)))
    (hn : Counts s n) (hu : Writes s (fun a => coeffs (u a)))
    (hm : Counts s m) (hv : Writes s (fun a => coeffs (v a))) :
    Tests s (fun a => matchesProduct (b a) (u a) (v a)) := by
  let r := fun a => d a + 1
  have i := Counts.column s r
  have h := convolution (hn.row r) (hm.row r) (hu.row r) (hv.row r) i
  have g := read_monic (hd.row r) (hb.row r) i
  apply all_range (hd.add (Counts.constant _ 1))
  refine (h.xor g).not.same fun z => ?_
  exact (by decide : ∀ x y : ZMod 2, (!Bool.xor (coefficientCode x) (coefficientCode y)) =
    decide (x=y)) _ _

end NPOracle.BinaryResidue.Uniform
