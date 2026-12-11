import Theoretical.Rank.KrentelReplay
import Paper.NegativeSharp

namespace NPOracle.Krentel

open BitEmit BitOracleReplay BitQuerySubstitution BitOracleTime TodaExistential.Timed
  BitOracleCount SATQueryCertificate

def width (p : Polynomial Nat) (w : List Bool) := (p.eval w.length).log2 + 1
def slots (p : Polynomial Nat) (w : List Bool) := 2 ^ width p w

theorem width_clock (p : Polynomial Nat) : Counts id (width p) := by
  have size := (Writes.input (id : List Bool → List Bool)).length.eval p
  have h := (size.add (Counts.constant _ 1)).clog
  refine (h.add ((Counts.constant _ 1).sub size)).same fun w => ?_
  unfold width
  simp only [id_eq]
  generalize p.eval w.length = n
  by_cases hn : n = 0
  · simp [hn]
  have lo : n.log2 < Nat.clog 2 (n+1) := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (Nat.lt_succ_of_le (Nat.log2_self_le hn))
  have hi : Nat.clog 2 (n+1) ≤ n.log2 + 1 := Nat.clog_le_of_le_pow (Nat.lt_log2_self (n := n))
  omega

theorem slots_clock (p : Polynomial Nat) : Counts id (slots p) := by
  have size := (Writes.input (id : List Bool → List Bool)).length.eval p
  apply (width_clock p).binaryPower ((size.add (Counts.constant _ 1)).mul (Counts.constant _ 2))
  intro w
  simp only [width,id_eq,pow_succ]
  apply Nat.mul_le_mul_right
  generalize p.eval w.length = n
  by_cases h : n = 0
  · simp [h]
  exact (Nat.log2_self_le h).trans (Nat.le_succ _)

private theorem recover {n : Nat} (x : Transcript n) (bits : List Bool)
    (h : decode bits = 2 * binaryValue x) (i : Fin n) :
    bits.reverse[i.val+1]?.getD false = (List.ofFn x).reverse[i.val]?.getD false := by
  rw [← CountDigit.decoded,← CountDigit.decoded,decode_transcript,h,← Nat.testBit_div_two_pow]
  simp

theorem post_writer (M : Machine) (O : List Bool → Prop) (time p : Polynomial Nat)
    (f : List Bool → List Bool) (qs : List Bool → List (List Bool))
    (log : ∀ w, TracedReturns M (characteristic O) w (f w) (time.eval w.length) (qs w))
    (budget : ∀ w, (qs w).length ≤ width p w)
    (g : List Bool → List Bool)
    (hg : ∀ w, decode (g w) = 2 * binaryValue
      (padded M w (width p w) (run (guarded M O w (time.eval w.length))))) :
    Writes (fun w => frame w (g w)) f := by
  let s := fun w => frame w (g w)
  obtain ⟨hw,hv⟩ := read_frame (w := id) (r := g) (Writes.input s)
  have hn := (width_clock p).pull id hw
  let x := fun w : List Bool => padded M w (width p w) (run (guarded M O w (time.eval w.length)))
  let r := fun w (i : Fin (width p w)) => (List.ofFn (x w)).reverse[i.val]?.getD false
  have rev : Writes s (fun w => List.ofFn (r w)) := by
    apply Writes.digits hn
    have col := (Counts.column s (width p)).add (Counts.constant _ 1)
    exact (((hv.map BitEmit.reverse).row (width p)).bit col).same fun z =>
      recover (x z.1) _ (hg z.1) z.2
  apply output_writer M O hw (hw.length.eval time) log budget
  refine (rev.map BitEmit.reverse).eq fun w => ?_
  change (List.ofFn (r w)).reverse = List.ofFn (x w)
  apply List.reverse_injective
  rw [List.reverse_reverse]
  apply List.ext_getElem
  · simp
  intro i hi hi'
  rw [List.getElem_ofFn]
  unfold r
  rw [List.getElem?_eq_getElem hi']
  rfl

end NPOracle.Krentel
