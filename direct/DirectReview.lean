import DirectGain
open Shannon
namespace Shannon.Flower.Wide.Direct
#print axioms ordinary
#print axioms improved
#print axioms exactCheck
#print axioms DirectPrice.logcheck
#check ordinary
#check improved
#check strict_gain
example : (1.5860586704673303540600560969:ℝ) - 1.586054912365 =
    0.0000037581023303540600560969 := by norm_num
example : (1.5860586704673303540600560969:ℝ) - 1.586058460299844207966849284 =
    0.0000002101674861460932068129 := by norm_num
end Shannon.Flower.Wide.Direct
