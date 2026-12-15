import ZwsCheckGateLinear

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma power2_0 (s : ℝ) (hs : 0 ≤ s) :
    moment 0 2 s = 1*s^0 + 12*s^1 + 36*s^2 := by
  rw [moment_zero _ hs]
  ring

lemma power2_1 (s : ℝ) (hs : 0 ≤ s) :
    moment 1 2 s = 1*s^1 + 12*s^2 + 48*s^3 + 72*s^4 + (216/5)*s^5 := by
  have e := (Eval.add (Eval.add (ev2 s 1 0) (ev2 s 12 1)) (ev2 s 36 2))
  refine (evaluate (d:=0) hs power2_0 e).trans ?_
  unfold monoInt
  push_cast
  ring

lemma power2_2 (s : ℝ) (hs : 0 ≤ s) :
    moment 2 2 s = (1/2)*s^2 + 6*s^3 + 27*s^4 + (288/5)*s^5 + (324/5)*s^6 + (1296/35)*s^7 + (324/35)*s^8 := by
  have e := (Eval.add (Eval.add (Eval.add (Eval.add (ev2 s 1 1) (ev2 s 12 2)) (ev2 s 48 3)) (ev2 s 72 4)) (ev2 s (216/5) 5))
  refine (evaluate (d:=1) hs power2_1 e).trans ?_
  unfold monoInt
  push_cast
  ring

lemma power2_3 (s : ℝ) (hs : 0 ≤ s) :
    moment 3 2 s = (1/6)*s^3 + 2*s^4 + (48/5)*s^5 + 24*s^6 + (1224/35)*s^7 + (216/7)*s^8 + (576/35)*s^9 + (864/175)*s^10 + (1296/1925)*s^11 := by
  have e := (Eval.add (Eval.add (Eval.add (Eval.add (Eval.add (Eval.add (ev2 s (1/2) 2) (ev2 s 6 3)) (ev2 s 27 4)) (ev2 s (288/5) 5)) (ev2 s (324/5) 6)) (ev2 s (1296/35) 7)) (ev2 s (324/35) 8))
  refine (evaluate (d:=2) hs power2_2 e).trans ?_
  unfold monoInt
  push_cast
  ring

lemma power2_4 (s : ℝ) (hs : 0 ≤ s) :
    moment 4 2 s = (1/24)*s^4 + (1/2)*s^5 + (5/2)*s^6 + (48/7)*s^7 + (81/7)*s^8 + (444/35)*s^9 + (324/35)*s^10 + (1728/385)*s^11 + (108/77)*s^12 + (1296/5005)*s^13 + (3888/175175)*s^14 := by
  have e := (Eval.add (Eval.add (Eval.add (Eval.add (Eval.add (Eval.add (Eval.add (Eval.add (ev2 s (1/6) 3) (ev2 s 2 4)) (ev2 s (48/5) 5)) (ev2 s 24 6)) (ev2 s (1224/35) 7)) (ev2 s (216/7) 8)) (ev2 s (576/35) 9)) (ev2 s (864/175) 10)) (ev2 s (1296/1925) 11))
  refine (evaluate (d:=3) hs power2_3 e).trans ?_
  unfold monoInt
  push_cast
  ring

#print axioms power2_1
#print axioms power2_2
#print axioms power2_3
#print axioms power2_4

end ZwsAudit.Gate
end
