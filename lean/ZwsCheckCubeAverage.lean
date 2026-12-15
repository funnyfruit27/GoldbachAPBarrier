import ZwsCheckCubeFlat

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory SpectralChen
open ZwsAudit.Shell
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {φ : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

lemma box_mul (c x : ℝ) (f : ℝ → ℝ) :
    box (fun t => c * f t) x = c * box f x := by
  rw [box,box,intervalIntegral.integral_const_mul,mul_div_assoc]

lemma box_sum (x : ℝ) (U : Finset ℕ) (hc : ∀ i ∈ U, Continuous (g i)) :
    box (fun t => ∑ i ∈ U, g i t) x = ∑ i ∈ U, box (g i) x := by
  have h (i : ℕ) (hi : i ∈ U) : Continuous (fun t => g i (x+t)) :=
    (hc i hi).comp (continuous_const.add continuous_id)
  rw [box,intervalIntegral.integral_finsetSum (f:=fun i t => g i (x+t))
    (fun i hi => (h i hi).intervalIntegrable _ _),sum_div]
  rfl

lemma box_twice (hb : ∀ t ∈ Set.Icc (0:ℝ) (2*gap), |φ t| ≤ C) :
    |box (box φ) 0| ≤ C := by
  refine box_bound _ fun u hu => box_bound _ fun v hv => ?_
  rw [zero_add]
  exact hb _ ⟨add_nonneg hu.1 hv.1,by linarith only [hu.2,hv.2]⟩

def mask (n m : ℕ) (a : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  ∑ d ∈ m.divisors, mob d * f (a+2*gap-coordinate n d+z)

lemma mask_cont (n m : ℕ) (a : ℝ) (hf : Continuous φ) :
    Continuous (mask n m a φ) := by unfold mask;fun_prop

lemma mask_box (n m : ℕ) (a x : ℝ) (hf : Continuous φ) :
    mask n m a (box φ) x = box (mask n m a φ) x := by
  unfold mask
  rw [box_sum x _ (g:=fun d z => mob d * φ (a+2*gap-coordinate n d+z)) (by intros;fun_prop)]
  refine sum_congr rfl fun d _ => ?_
  rw [box_mul]
  simp only [box,add_assoc]

lemma mask_clip (n m : ℕ) (a x : ℝ) :
    mask n m a clip x = Quarter.psi n (a+x) (a+2*gap+x) m := by
  refine sum_congr rfl fun d _ => ?_
  simp only [clip,Quarter.cut,ramp]
  rw [show a+2*gap-coordinate n d+x=a+2*gap+x-coordinate n d by ring,
      show a+2*gap+x-coordinate n d-2*gap=a+x-coordinate n d by ring,
      show a+2*gap+x-(a+x)=2*gap by ring]

#print axioms box_twice
#print axioms mask_box
#print axioms mask_clip

end ZwsAudit.Cube
end
