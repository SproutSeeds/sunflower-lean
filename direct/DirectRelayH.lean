import DirectPrice
import Shannon.SunRelayH
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayH comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayH
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  100000589249978335706,99999368350645568016,99991713580729998098,99998949264705410416,99999428990253303243,99999652244858376639,
  99998587590348807739,99999353213661126291,100013470849646320930]

def input := RelayH.rows.zip prices
example : prices.length = RelayH.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayH.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayH
