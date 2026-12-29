import Statement.Inverse.Repair.PartitionData
import Paper.Inverse.Repair.LocalLoss
import Paper.Inverse.Readers.ReaderBlocks

/-! # One repair per frame and per new question, shared by all occurrences -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

theorem Layout.label_fits (h : Fits F D.edge z P) (b : Mark R K) :
    Fits F (fun i j : Slot => i ≠ j) z (P ∘ D.label b) := by
  rcases b with k|⟨r,q⟩
  · have ht := Layout.frame_fits h k
    exact ⟨fun _ => ht.proj _,fun _ => ht.coeff _,
      fun i j hn => ht.edge _ _ ((place_injective basePair).ne hn)⟩
  · have ht := Layout.reader_fits h r
    exact ⟨fun i => ht.proj (Reader.block q.1 i),fun i => ht.coeff (Reader.block q.1 i),
      fun i j hn => ht.edge _ _ (Or.inl ⟨q.1,i,j,hn,rfl,rfl⟩)⟩

theorem mark_cap (h : Fits F D.edge z P) (hz : 10*z < 1) (b : Mark R K) :
    totalRank (P ∘ D.label b) ≤ d := by
  let e := (Equiv.ofBijective basePair.place (place_bijective basePair)).symm
  exact (reindex_repair e (Layout.label_fits h b) hz).1

theorem choose_repairs (h : Fits F D.edge z P) (hz : 10*z < 1) :
    ∃ Q, Repairs D P z Q := by
  choose T ht hf he using fun k => local_repair (Layout.frame_fits h k) hz
  let e := (Equiv.ofBijective basePair.place (place_bijective basePair)).symm
  choose W hw hu hy using fun r q =>
    (reindex_repair e (Layout.label_fits h (.inr (r,q))) hz).2
  exact ⟨⟨T,W⟩,fun k => ⟨ht k,hf k,he k⟩,fun r q => ⟨hw r q,hu r q,hy r q⟩⟩

theorem Repairs.frame_near {Q : Choices R K d} (h : Repairs D P z Q) (k : K)
    (hc : Charged D P z a (.inl k)) (i : Axis) :
    Near a 21 (Q.base k i) (P (rail k i)) := by
  rw [Charged,markLost,D.base_score] at hc
  exact (h.base k).close a hc i

end BoundaryDomains.Compiler
