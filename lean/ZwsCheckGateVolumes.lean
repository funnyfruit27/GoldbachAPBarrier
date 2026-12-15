import ZwsCheckGateLinear

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma power0_0 (s : ℝ) (hs : 0 ≤ s) :
    moment 0 0 s = 1*s^0 := by
  rw [moment_zero _ hs]
  ring

lemma power0_1 (s : ℝ) (hs : 0 ≤ s) :
    moment 1 0 s = 1*s^1 := by
  have e := (ev0 s 1 0)
  refine (evaluate (d:=0) hs power0_0 e).trans ?_
  unfold monoInt
  push_cast
  ring

lemma power0_2 (s : ℝ) (hs : 0 ≤ s) :
    moment 2 0 s = (1/2)*s^2 := by
  have e := (ev0 s 1 1)
  refine (evaluate (d:=1) hs power0_1 e).trans ?_
  unfold monoInt
  push_cast
  ring

lemma power0_3 (s : ℝ) (hs : 0 ≤ s) :
    moment 3 0 s = (1/6)*s^3 := by
  have e := (ev0 s (1/2) 2)
  refine (evaluate (d:=2) hs power0_2 e).trans ?_
  unfold monoInt
  push_cast
  ring

lemma power0_4 (s : ℝ) (hs : 0 ≤ s) :
    moment 4 0 s = (1/24)*s^4 := by
  have e := (ev0 s (1/6) 3)
  refine (evaluate (d:=3) hs power0_3 e).trans ?_
  unfold monoInt
  push_cast
  ring

#print axioms power0_1
#print axioms power0_2
#print axioms power0_3
#print axioms power0_4

end ZwsAudit.Gate
end
