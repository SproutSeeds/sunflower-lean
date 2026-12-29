import DirectPrice
import Shannon.SunRelayB
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayB comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayB
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  99999635961121714855,99999390549827687179,99998284836455973213,99999652643988649093,99999624129167079577,99998842238784657616,
  99999664808131641314,99999215151634268743,99999782425004588544]

def input := RelayB.rows.zip prices
example : prices.length = RelayB.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayB.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayB
