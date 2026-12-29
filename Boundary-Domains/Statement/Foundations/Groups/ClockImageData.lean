import Statement.Foundations.Groups.ImageData
import Mathlib.FieldTheory.Finite.GaloisField

/-! # A diagonal operator and a multiplicative shift over a finite field -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

abbrev Carrier (K : Type) [Field K] := Matrix Kˣ Kˣ K

def tone (K : Type) [Field K] [DecidableEq K] : Carrier K :=
  diagonal (fun i => i.val)

def reverseTone (K : Type) [Field K] [DecidableEq K] : Carrier K :=
  diagonal (fun i => (i⁻¹).val)

def shift (w : Kˣ) : Carrier K :=
  Matrix.of fun i j => if i = w*j then 1 else 0

def clockAlphabet (w : Kˣ) : Fin 5 → Carrier K :=
  ![1,tone K,reverseTone K,shift w,shift w⁻¹]

def scalarUnit (w : Kˣ) : (SixRows (Carrier K))ˣ :=
  Units.map (algebraMap K (SixRows (Carrier K))).toMonoidHom w

end BoundaryDomains.RootTable
