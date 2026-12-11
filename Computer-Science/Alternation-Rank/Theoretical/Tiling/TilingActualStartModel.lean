import Theoretical.Tiling.TilingCompilationTMModel

namespace NPOracle.GridTiling.TilingActualStart

open Turing TilingCompilationTM

noncomputable section

/-- Use the same compiler up to the prepared output configuration, then
halt with query count, sign tables, formula, and threshold still on tape. -/
def instructions : Label → Code
  | .enterOutput => .load (fun _ => .sign TilingSignTM.clear) .halt
  | l => TilingCompilationTM.instructions l

def machine : FinTM2 := { TilingCompilationTM.machine with m := instructions }

end

end NPOracle.GridTiling.TilingActualStart
