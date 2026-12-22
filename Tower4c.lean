import Tower4c.ScalarAndLog
import Tower4c.Heights
import Tower4c.Bins0
import Tower4c.Bins1
import Tower4c.Bins2
import Tower4c.Bins3
import Tower4c.Bins4
import Tower4c.Bins5
import Tower4c.Bins6
import Tower4c.Bins7

namespace Tower4c

/-- Master theorem certifying all scalar constants, 24-term atanh C_4c < 2.505331884269847,
    verified SumTree heights (all 16,384 ord + 16,384 oth + pointwise min),
    and all 32,768 exact integer bin residual inequalities at RATE=12288, MU=0.5805185281168. -/
theorem all_4c_checks_proved :
    checkRateOrder = true
    ∧ checkScalarConstants = true
    ∧ checkC4cConversion = true
    ∧ checkHeightsValid = true
    ∧ ((Bins0.chunk.size == 4096 && checkChunk Bins0.chunk) = true ∧ (Bins1.chunk.size == 4096 && checkChunk Bins1.chunk) = true ∧ (Bins2.chunk.size == 4096 && checkChunk Bins2.chunk) = true ∧ (Bins3.chunk.size == 4096 && checkChunk Bins3.chunk) = true ∧ (Bins4.chunk.size == 4096 && checkChunk Bins4.chunk) = true ∧ (Bins5.chunk.size == 4096 && checkChunk Bins5.chunk) = true ∧ (Bins6.chunk.size == 4096 && checkChunk Bins6.chunk) = true ∧ (Bins7.chunk.size == 4096 && checkChunk Bins7.chunk) = true) :=
  ⟨rate_order_proved, scalar_constants_proved, c4c_conversion_proved, heights_valid,
   Bins0.proved, Bins1.proved, Bins2.proved, Bins3.proved, Bins4.proved, Bins5.proved, Bins6.proved, Bins7.proved⟩

end Tower4c
