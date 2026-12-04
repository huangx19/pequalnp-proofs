import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139399_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wit : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.not, [9]⟩], 10⟩
theorem wfan : FanInTwo wit := by
  unfold FanInTwo
  simp [wit]
end PEqualNP.Outside.L_meta_139399_aux

set_option maxRecDepth 40000 in
theorem PEqualNP.Outside.L_meta_139399 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738554676574970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_139399_aux.wit, PEqualNP.Outside.L_meta_139399_aux.wfan, by decide, ?_⟩
  decide +kernel
