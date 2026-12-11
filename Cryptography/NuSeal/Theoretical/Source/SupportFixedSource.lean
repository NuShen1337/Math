import Theoretical.Source.SupportFixedCover
import Theoretical.Source.FixedNormalizationSource

/-! End-to-end finite source semantics from the actual public NAND support
relation, using the checked PCP, actual repetition and actual normalizer.
No gap-map correctness premise is imported. The circuit implementation of
the preceding incidence query is a separate construction obligation. -/
set_option maxRecDepth 8000
noncomputable section
namespace NuSeal.Exploration.SupportFixedSource
open NandArithmetic SupportRegCSPBridge SourcePromise
local instance : Complexity.NumEnc Complexity.DinurAlpha :=
  Complexity.NumEnc.ofFintype Complexity.DinurAlpha

theorem rows_pos {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) :
    0<(SupportFixedCover.cover f key t).rows :=
  NumberedFixedCover.rows_pos (uniformSourceRegCSP f key) (uniformSourceRegCSP_order_pos f key) t

def source {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) : SquareSource :=
  FixedNormalizationSource.source (SupportFixedCover.cover f key t) (rows_pos f key t)

theorem index_key_independent {r k : Nat} (f : Circuit (1+r) k)
    (key other : Fin k → Bool) (t : Nat) : (source f key t).index=(source f other t).index := by
  obtain ⟨hr,hc,hk⟩ := SupportFixedCover.dimensions_key_independent f key other t
  change normalizationIndex _ _ _=normalizationIndex _ _ _
  rw [hr,hc,hk]

theorem index_polynomial (t : Nat) :
    ∃ C d : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
      (source f key t).index ≤ C*(f.gates+f.wires+k+2)^d := by
  obtain ⟨C,d,hC⟩ := SupportFixedCover.size_polynomial t
  refine ⟨32*C^2,2*d,?_⟩
  intro r k f key
  let B := SupportFixedCover.cover f key t
  let n := f.gates+f.wires+k+2
  have h := hC r k f key
  have hc : B.columns≤C*n^d := by dsimp [B,n]; omega
  have hr : B.rows+B.columns+1≤C*n^d := by dsimp [B,n]; omega
  have hi := Nat.le_of_lt (FixedNormalizationSource.source_index_bound B (rows_pos f key t))
  calc
    (source f key t).index ≤ 32*(B.rows+B.columns+1)*B.columns := hi
    _ ≤ 32*(C*n^d)*(C*n^d) := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hr) hc
    _ = (32*C^2)*n^(2*d) := by rw [Nat.mul_comm 2 d,pow_mul]; ring

/-- One fixed repetition count and one polynomial precede all source circuits
and all keys, including zero key width and zero tape width. -/
theorem fixed_support_source :
    ∃ t C d : Nat, 0<t ∧ ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
      let out := source f key t
      LegalIndex out.index ∧ BinaryMatrix out.matrix ∧
      16*rationalRank out.matrix≤out.index^2 ∧
      out.index≤C*(f.gates+f.wires+k+2)^d ∧
      (InSupport f key → Yes out.index out.matrix) ∧
      (¬InSupport f key → No out.index out.matrix) := by
  obtain ⟨t,ht,hcover⟩ := SupportFixedCover.fixed_support_gap32
  obtain ⟨C,d,hindex⟩ := index_polynomial t
  refine ⟨t,C,d,ht,fun r k f key => ?_⟩
  exact ⟨FixedNormalizationSource.source_legal _ _,FixedNormalizationSource.source_binary _ _,
    FixedNormalizationSource.source_rank _ _,hindex r k f key,
    fun hy => FixedNormalizationSource.source_yes _ _ ((hcover r k f key).1 hy),
    fun hn => FixedNormalizationSource.source_no _ _ ((hcover r k f key).2 hn)⟩

end NuSeal.Exploration.SupportFixedSource
#print axioms NuSeal.Exploration.SupportFixedSource.fixed_support_source
#print axioms NuSeal.Exploration.SupportFixedSource.index_key_independent
