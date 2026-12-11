import Theoretical.Source.SourceProgramSerializationRecordExpr

/-! # Uniform polynomial bounds for concrete record assemblers -/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand

/-- Uniformly bounds every individual expression produced by an assembler. -/
def assemblerCost (S C : Nat) : Nat := 100*(S+1)^4*(C+1)

theorem composeCost_mono {k a b P Q S C : Nat}
    (hk : k ≤ S) (ha : a ≤ S) (hb : b ≤ S) (hp : P ≤ C) (hq : Q ≤ C) :
    composeCost k a b P Q ≤ composeCost S S S C C := by
  unfold composeCost compSizeCost compEdgeCost compOutputCost
  gcongr

theorem composeCost_le_assemblerCost (S C : Nat) :
    composeCost S S S C C ≤ assemblerCost S C := by
  unfold composeCost compSizeCost compEdgeCost compOutputCost assemblerCost
  ring_nf
  omega

theorem composeCost_uniform {k a b P Q S C : Nat}
    (hk : k ≤ S) (ha : a ≤ S) (hb : b ≤ S) (hp : P ≤ C) (hq : Q ≤ C) :
    composeCost k a b P Q ≤ assemblerCost S C :=
  (composeCost_mono hk ha hb hp hq).trans (composeCost_le_assemblerCost S C)

theorem composeExpr_bounded_uniform {input n k r a b P Q S C : Nat}
    (p : RecordExpr input n k a) (q : RecordExpr input k r b)
    (hp : p.Bounded P) (hq : q.Bounded Q)
    (hk : k ≤ S) (ha : a ≤ S) (hb : b ≤ S) (hP : P ≤ C) (hQ : Q ≤ C) :
    (composeExpr p q).Bounded (assemblerCost S C) :=
  RecordExpr.bounded_mono (composeExpr_bounded p q hp hq) (composeCost_uniform hk ha hb hP hQ)

theorem fanoutCost_le_assemblerCost (S C : Nat) :
    C+composeCost S S S C C ≤ assemblerCost S C := by
  unfold composeCost compSizeCost compEdgeCost compOutputCost assemblerCost
  ring_nf
  omega

theorem fanoutExpr_bounded_uniform {input n k r a b P Q S C : Nat}
    (p : RecordExpr input n k a) (q : RecordExpr input n r b)
    (hp : p.Bounded P) (hq : q.Bounded Q)
    (hn : n ≤ S) (ha : a ≤ S) (hb : b ≤ S) (hP : P ≤ C) (hQ : Q ≤ C) :
    (fanoutExpr p q).Bounded (assemblerCost S C) :=
  RecordExpr.bounded_mono (fanoutExpr_bounded p q hp hq)
    ((Nat.add_le_add hP (composeCost_mono hn ha hb hP hQ)).trans
      (fanoutCost_le_assemblerCost S C))

theorem relabelExpr_bounded_uniform {input n k cap r C S : Nat}
    (p : RecordExpr input n k cap) (hp : p.Bounded C) (f : Fin n → Fin r)
    (hn : n ≤ S) (hc : cap ≤ S) : (relabelExpr p f).Bounded (assemblerCost S C) := by
  apply RecordExpr.bounded_mono (relabelExpr_bounded p hp f)
  calc
    C+(n+cap)*(C+5) ≤ C+(S+S)*(C+5) := by gcongr
    _ ≤ assemblerCost S C := by unfold assemblerCost; ring_nf; omega

theorem chooseExpr_bounded_uniform {input n k a b T P Q C S : Nat}
    (bit : Expr input) (yes : RecordExpr input n k a) (no : RecordExpr input n k b)
    (ht : bit.cost ≤ T) (hp : yes.Bounded P) (hq : no.Bounded Q)
    (hT : T ≤ C) (hP : P ≤ C) (hQ : Q ≤ C) :
    (chooseExpr bit yes no).Bounded (assemblerCost S C) := by
  apply RecordExpr.bounded_mono (chooseExpr_bounded bit yes no ht hp hq)
  calc
    2*T+P+Q+4 ≤ 2*C+C+C+4 := by omega
    _ ≤ assemblerCost S C := by unfold assemblerCost; ring_nf; omega

/-- In particular, raw input records have a dimension-only polynomial bound. -/
theorem composeExpr_vars_bounded {input n k r a b S : Nat}
    (p : Fin (recordLength n k a) → Fin input)
    (q : Fin (recordLength k r b) → Fin input)
    (hk : k ≤ S) (ha : a ≤ S) (hb : b ≤ S) :
    (composeExpr (RecordExpr.vars input n k a p) (RecordExpr.vars input k r b q)).Bounded
      (100*(S+1)^4) := by
  simpa [assemblerCost] using composeExpr_bounded_uniform
    (RecordExpr.vars input n k a p) (RecordExpr.vars input k r b q)
    (RecordExpr.vars_bounded input n k a p) (RecordExpr.vars_bounded input k r b q)
    hk ha hb (Nat.le_refl 0) (Nat.le_refl 0)

/-- A sharper dimension-only cubic bound for freshly wired record inputs. -/
theorem composeCost_zero_uniform {k a b S : Nat}
    (hk : k ≤ S) (ha : a ≤ S) (hb : b ≤ S) :
    composeCost k a b 0 0 ≤ 64*(S+1)^3 := by
  apply (composeCost_mono hk ha hb (Nat.le_refl 0) (Nat.le_refl 0)).trans
  unfold composeCost compSizeCost compEdgeCost compOutputCost
  ring_nf
  omega

/-- Fixed record packing has quadratic public length. -/
theorem recordLength_uniform {n k cap S : Nat}
    (hn : n ≤ S) (hk : k ≤ S) (hc : cap ≤ S) :
    recordLength n k cap ≤ 7*(S+1)^2 := by
  calc
    recordLength n k cap ≤ recordLength S S S := by unfold recordLength; gcongr
    _ ≤ 7*(S+1)^2 := by unfold recordLength; ring_nf; omega

end NuSeal.SourceProgramSerialization
