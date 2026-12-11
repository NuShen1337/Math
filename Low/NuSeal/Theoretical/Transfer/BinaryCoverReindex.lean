import Theoretical.Source.HolensteinBridgeTotalSource

/-! Transport only finite dimensions. Runtime incidence data and all covering
families are unchanged up to the equality-induced finite coordinate maps. -/
namespace NuSeal.Exploration.BinaryCoverReindex
open HolensteinBridge.TotalSource

def reindex (B : BinaryCover) (M J K : Nat)
    (hM : B.rows=M) (hJ : B.columns=J) (hK : B.threshold=K) : BinaryCover where
  rows := M
  columns := J
  threshold := K
  threshold_pos := hK ▸ B.threshold_pos
  threshold_le_columns := by rw [←hK,←hJ]; exact B.threshold_le_columns
  entry r c := B.entry (Fin.cast hM.symm r) (Fin.cast hJ.symm c)

theorem reindex_eq (B : BinaryCover) (M J K : Nat)
    (hM : B.rows=M) (hJ : B.columns=J) (hK : B.threshold=K) :
    reindex B M J K hM hJ hK=B := by
  subst M J K
  rfl

theorem reindex_yes (B : BinaryCover) (M J K : Nat)
    (hM : B.rows=M) (hJ : B.columns=J) (hK : B.threshold=K) (hy : B.Yes) :
    (reindex B M J K hM hJ hK).Yes := by
  rw [reindex_eq]
  exact hy

theorem reindex_no (B : BinaryCover) (M J K : Nat)
    (hM : B.rows=M) (hJ : B.columns=J) (hK : B.threshold=K) (hn : B.No) :
    (reindex B M J K hM hJ hK).No := by
  rw [reindex_eq]
  exact hn

end NuSeal.Exploration.BinaryCoverReindex
