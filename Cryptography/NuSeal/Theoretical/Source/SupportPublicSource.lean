import Theoretical.Source.SupportFixedSource
import Theoretical.Transfer.BinaryCoverReindex
import Theoretical.Source.EncodedCoverPublic

/-! Freeze every source coordinate space at the all-false reference key.
The actual runtime cover is only equality-reindexed, without changing a single
incidence bit or either promise. Its normalized matrix has one public type. -/
set_option maxRecDepth 8000
noncomputable section
namespace NuSeal.Exploration.SupportPublicSource
open Complexity NandArithmetic SupportRegCSPBridge HolensteinBridge.TotalSource
local instance : NumEnc DinurAlpha := NumEnc.ofFintype DinurAlpha

def rows {r k : Nat} (f : Circuit (1+r) k) (t : Nat) :=
  (SupportFixedCover.cover f (fun _ => false) t).rows

def columns {r k : Nat} (f : Circuit (1+r) k) (t : Nat) :=
  (SupportFixedCover.cover f (fun _ => false) t).columns

def threshold {r k : Nat} (f : Circuit (1+r) k) (t : Nat) :=
  (SupportFixedCover.cover f (fun _ => false) t).threshold

def cover {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) : BinaryCover :=
  BinaryCoverReindex.reindex (SupportFixedCover.cover f key t) (rows f t) (columns f t) (threshold f t)
    (SupportFixedCover.dimensions_key_independent f key (fun _ => false) t).1
    (SupportFixedCover.dimensions_key_independent f key (fun _ => false) t).2.1
    (SupportFixedCover.dimensions_key_independent f key (fun _ => false) t).2.2

@[simp] theorem cover_eq {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) :
    cover f key t=SupportFixedCover.cover f key t := BinaryCoverReindex.reindex_eq _ _ _ _ _ _ _

theorem rows_pos {r k : Nat} (f : Circuit (1+r) k) (t : Nat) : 0<rows f t :=
  SupportFixedSource.rows_pos f (fun _ => false) t

def source {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) : SourcePromise.SquareSource :=
  FixedNormalizationSource.source (cover f key t) (rows_pos f t)

def index {r k : Nat} (f : Circuit (1+r) k) (t : Nat) : Nat :=
  SourcePromise.normalizationIndex (rows f t) (columns f t) (threshold f t)

@[simp] theorem source_index {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) :
    (source f key t).index=index f t := rfl

/-- The public matrix type no longer depends on the runtime key. -/
def matrix {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) :
    Fin ((index f t)^2) → Fin ((index f t)^2) → Int := (source f key t).matrix

theorem source_eq {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) :
    source f key t=SupportFixedSource.source f key t := by
  unfold source
  simp only [cover_eq]
  rfl

theorem index_polynomial (t : Nat) : ∃ C d : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k),
    index f t≤C*(f.gates+f.wires+k+2)^d := by
  obtain ⟨C,d,h⟩ := SupportFixedSource.index_polynomial t
  refine ⟨C,d,fun r k f => ?_⟩
  have hh := h r k f (fun _ => false)
  rw [←source_eq] at hh
  exact hh

theorem index_legal {r k : Nat} (f : Circuit (1+r) k) (t : Nat) : SourcePromise.LegalIndex (index f t) :=
  FixedNormalizationSource.source_legal (cover f (fun _ => false) t) (rows_pos f t)

/-- A fully public dimension and genuine runtime-key YES/NO source matrix. -/
theorem fixed_public_source :
    ∃ t C d : Nat, 0<t ∧ ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
      SourcePromise.LegalIndex (index f t) ∧ BinaryMatrix (matrix f key t) ∧
      index f t≤C*(f.gates+f.wires+k+2)^d ∧
      (InSupport f key → SourcePromise.Yes (index f t) (matrix f key t)) ∧
      (¬InSupport f key → SourcePromise.No (index f t) (matrix f key t)) := by
  obtain ⟨t,C,d,ht,h⟩ := SupportFixedSource.fixed_support_source
  refine ⟨t,C,d,ht,fun r k f key => ?_⟩
  change SourcePromise.LegalIndex (source f key t).index ∧
    BinaryMatrix (source f key t).matrix ∧
    (source f key t).index≤C*(f.gates+f.wires+k+2)^d ∧
    (InSupport f key → SourcePromise.Yes (source f key t).index (source f key t).matrix) ∧
    (¬InSupport f key → SourcePromise.No (source f key t).index (source f key t).matrix)
  rw [source_eq]
  have hh := h r k f key
  exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩

end NuSeal.Exploration.SupportPublicSource
#print axioms NuSeal.Exploration.SupportPublicSource.fixed_public_source
