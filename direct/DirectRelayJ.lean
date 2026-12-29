import DirectPrice
import Shannon.SunRelayJ
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayJ comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayJ
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  100085844568935271364,99989697004835732109,99998014516199712077,99999679786090125919,99999529248479144588,99999781583310216083,
  100016500963433121046,99996856129632839028,100028049063835852020,100069817182082578685,100029771130244358818,99993957669667004770]

def input := RelayJ.rows.zip prices
example : prices.length = RelayJ.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayJ.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayJ
