import DirectPrice
import Shannon.SunRelayI
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayI comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayI
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  99993901375926398089,99998289579277602911,99998805866318358425,99998448046876970784,99989990520425643036,99999690220441632387,
  100001547125125878409,100001762974076303634,99997586389110446643,100001084929971101426]

def input := RelayI.rows.zip prices
example : prices.length = RelayI.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayI.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayI
