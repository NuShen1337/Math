import Statement.OriginalScalar

open NuSeal.OriginalScalar

/-! A small differential check. CDF endpoints and error words are taken from the
original scalar implementation's cdf.tsv and profile_edges.tsv fixtures. -/
def main : IO Unit := do
  let examples : List (Rat × Nat × Rat × Rat) :=
    [(0,8,1/2,1/2), (1/2,8,177/256,709/1024), (-1/2,8,315/1024,79/256),
     (19/7,8,255/256,1021/1024), (1/268434,8,1/2,513/1024),
     (1/2,64,51020924238796086221/73786976294838206464,
              25510462119398043111/36893488147419103232)]
  for (x,prec,lo,hi) in examples do
    unless cdf x prec == (lo,hi) do throw <| IO.userError s!"CDF endpoints at {x}, precision {prec}"
  let words : List (Nat × Int) := [(0,-5201506), (2^1088-1,0), (2^1088,0)]
  for (w,value) in words do
    unless errorValue (BitVec.ofNat 1089 w) == value do throw <| IO.userError s!"Error word mismatch at {w}"
  let gridCases : List (Nat × Nat × Nat) :=
    [(0,0,0), (1,65535,1), (1,65536,0), (q-1,0,0), (q-1,q-1,65535)]
  for (x,w,z) in gridCases do
    unless (roundGrid x (BitVec.ofNat 1094 w)).toNat == z do throw <| IO.userError s!"Grid at {x}, {w}"
  IO.println s!"Passed {examples.length} rational CDF vectors, {words.length} full-width error words and {gridCases.length} grid endpoints."
