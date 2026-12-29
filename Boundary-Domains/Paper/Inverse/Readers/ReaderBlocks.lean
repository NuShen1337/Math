import Statement.Inverse.Compiler.MarkData
import Paper.Inverse.Readers.AttachReader

/-! # Reading the score of any shared frame or added clique -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {R K : Type} {D : Layout R K} {P : Table (Site R K) d}

theorem Layout.reader_fits (h : Fits F D.edge z P) (r : R) :
    Fits F Reader.edge z (P ∘ D.atReader r) := by
  exact ⟨fun _ => h.proj _,fun _ => h.coeff _,
    fun _ _ he => h.edge _ _ (Or.inr ⟨r,_,_,he,rfl,rfl⟩)⟩

theorem Layout.frame_fits (h : Fits F D.edge z P) (k : K) :
    Fits F (fun i j : Axis => i ≠ j) z (P ∘ rail k) := by
  exact ⟨fun _ => h.proj _,fun _ => h.coeff _,
    fun _ _ he => h.edge _ _ (Or.inl ⟨k,_,_,he,rfl,rfl⟩)⟩

theorem Layout.base_score (D : Layout R K) (P : Table (Site R K) d) (k : K) :
    totalRank (P ∘ D.label (.inl k)) = totalRank (P ∘ rail k) := by
  exact Equiv.sum_comp (Equiv.ofBijective _ (place_bijective basePair))
    (fun i => (P (rail k i)).rank)

theorem Layout.first_score (D : Layout R K) (P : Table (Site R K) d) (r : R) :
    totalRank (P ∘ D.atReader r ∘ Reader.block .r₁) = totalRank (P ∘ rail (D.host r)) := by
  rw [Layout.atReader,first_block]
  exact Equiv.sum_comp (Equiv.ofBijective _ (place_bijective (D.pair r)))
    (fun i => (P (rail (D.host r) i)).rank)

theorem Layout.first_left (D : Layout R K) (r : R) :
    D.atReader r (.inl (.r₁,false,false)) = rail (D.host r) (D.pair r).src := by
  rfl

theorem Layout.first_right (D : Layout R K) (r : R) :
    D.atReader r (.inl (.r₁,true,false)) = rail (D.host r) (D.pair r).dst := by
  rfl

theorem Layout.at_port (D : Layout R K) (r : R) (s : Bool) :
    D.atReader r (.inl (.c₂,false,s)) = port r s := by
  rfl

theorem Layout.read_full (h : Fits F D.edge 0 P)
    (hf : ∀ b, totalRank (P ∘ D.label b) = d) (r : R) :
    let k := D.host r
    let i := (D.pair r).src
    let j := (D.pair r).dst
    (P (rail k i)).rank = (P (rail k j)).rank ∧
    ∃ U, AxisMap (P (rail k i)) (P (rail k j)) U ∧
      ∀ s, P (port r s) = graph (P (rail k i)) (P (rail k j)) U s := by
  have hb (q) : totalRank ((P ∘ D.atReader r) ∘ Reader.block q) = d := by
    by_cases hq : q = .r₁
    · subst q
      rw [Function.comp_assoc,D.first_score,← D.base_score]
      apply hf
    · exact hf (.inr (r,⟨q,hq⟩))
  have he := reader_read (Layout.reader_fits h r) hb
  simp only [Function.comp_apply,D.first_left,D.first_right,D.at_port] at he
  exact he

theorem install_reader (D : Layout R K) (X : K → Table Axis d) (Y : R → Table NewAnswer d)
    (r : R) : install X Y ∘ D.atReader r = combine (D.pair r) (X (D.host r)) (Y r) := by
  rw [Layout.atReader,combine_map]
  rfl

end BoundaryDomains.Compiler
