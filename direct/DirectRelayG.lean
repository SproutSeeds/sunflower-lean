import DirectPrice
import Shannon.SunRelayG
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayG comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayG
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  99999578296934234710,100046715089350568625,99990403896249437770,99999671990287380405,100052649515137712978,100057237524758687131,
  100000111640008793567,100010340670967458797,100000193312537392556,100010703013955329882]

def input := RelayG.rows.zip prices
example : prices.length = RelayG.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayG.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayG
