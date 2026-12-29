import Statement.Foundations.Oracle.OracleData
import Statement.Foundations.Clipping.UnionData
import Mathlib.Combinatorics.Colex

/-! # A numbering by vertex counts and adjacency bits -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

structure Graph where
  n : ℕ
  G : SimpleGraph (Fin n)

def fromBits (n mask : ℕ) : Graph where
  n := n
  G :=
    { Adj i j := i ≠ j ∧
        (mask.testBit (Nat.pair i.val j.val) ∨ mask.testBit (Nat.pair j.val i.val))
      symm := ⟨fun _ _ h => ⟨Ne.symm h.1, Or.symm h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }

instance : Alphabet Graph where
  read k := fromBits k.unpair.1 k.unpair.2
  onto := by
    rintro ⟨n,G⟩
    let s := (Finset.univ.filter (fun x : Fin n × Fin n => G.Adj x.1 x.2)).image
      (fun x => Nat.pair x.1.val x.2.val)
    let m := Finset.equivBitIndices.symm s
    have he (x y : Fin n) : m.testBit (Nat.pair x.val y.val) ↔ G.Adj x y := by
      have hm : m.bitIndices.toFinset = s := Finset.equivBitIndices.apply_symm_apply s
      rw [← Nat.mem_bitIndices, ← List.mem_toFinset, hm, Finset.mem_image]
      constructor
      · rintro ⟨⟨u,v⟩, huv, heq⟩
        have hp := congrArg Nat.unpair heq
        simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
        obtain rfl := Fin.ext hp.1
        obtain rfl := Fin.ext hp.2
        exact (Finset.mem_filter.mp huv).2
      · intro h
        exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    refine ⟨Nat.pair n m, ?_⟩
    change fromBits (Nat.pair n m).unpair.1 (Nat.pair n m).unpair.2 = ⟨n, G⟩
    rw [Nat.unpair_pair]
    unfold fromBits
    congr 1
    ext i j
    change i ≠ j ∧ (m.testBit (Nat.pair i.val j.val) ∨ m.testBit (Nat.pair j.val i.val))
      ↔ G.Adj i j
    rw [he, he]
    exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm, fun h => ⟨h.ne,Or.inl h⟩⟩

def Graph.A (T : Graph) : ℝ := strict .complex T.G.Adj

def Graph.a (T : Graph) : ℝ := soft .complex T.G.Adj

def Graph.v (T : Graph) : ℝ := Clip.gap T.G

def Graph.S (T : Graph) (d : ℕ) (z : ℝ) : ℝ := optimum .complex T.G.Adj d z

def Graph.B (T : Graph) (z : ℝ) : ℝ := envelope .complex T.G.Adj z

end BoundaryDomains.Effective
