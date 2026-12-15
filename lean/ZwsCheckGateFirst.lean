import ZwsCheckGateLinear

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma power1_0 (s : ℝ) (hs : 0 ≤ s) :
    moment 0 1 s = 1*s^0 + 6*s^1 := by
  rw [moment_zero _ hs]
  ring

lemma power1_1 (s : ℝ) (hs : 0 ≤ s) :
    moment 1 1 s = 1*s^1 + 6*s^2 + 6*s^3 := by
  have e := (Eval.add (ev1 s 1 0) (ev1 s 6 1))
  refine (evaluate (d:=0) hs power1_0 e).trans ?_
  unfold monoInt
  push_cast
  ring

lemma power1_2 (s : ℝ) (hs : 0 ≤ s) :
    moment 2 1 s = (1/2)*s^2 + 3*s^3 + (9/2)*s^4 + (9/5)*s^5 := by
  have e := (Eval.add (Eval.add (ev1 s 1 1) (ev1 s 6 2)) (ev1 s 6 3))
  refine (evaluate (d:=1) hs power1_1 e).trans ?_
  unfold monoInt
  push_cast
  ring

lemma power1_3 (s : ℝ) (hs : 0 ≤ s) :
    moment 3 1 s = (1/6)*s^3 + 1*s^4 + (9/5)*s^5 + (6/5)*s^6 + (9/35)*s^7 := by
  have e := (Eval.add (Eval.add (Eval.add (ev1 s (1/2) 2) (ev1 s 3 3)) (ev1 s (9/2) 4)) (ev1 s (9/5) 5))
  refine (evaluate (d:=2) hs power1_2 e).trans ?_
  unfold monoInt
  push_cast
  ring

lemma power1_4 (s : ℝ) (hs : 0 ≤ s) :
    moment 4 1 s = (1/24)*s^4 + (1/4)*s^5 + (1/2)*s^6 + (3/7)*s^7 + (9/56)*s^8 + (3/140)*s^9 := by
  have e := (Eval.add (Eval.add (Eval.add (Eval.add (ev1 s (1/6) 3) (ev1 s 1 4)) (ev1 s (9/5) 5)) (ev1 s (6/5) 6)) (ev1 s (9/35) 7))
  refine (evaluate (d:=3) hs power1_3 e).trans ?_
  unfold monoInt
  push_cast
  ring

#print axioms power1_1
#print axioms power1_2
#print axioms power1_3
#print axioms power1_4

end ZwsAudit.Gate
end
