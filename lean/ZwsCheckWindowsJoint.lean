import ZwsCheckWindowsMixed

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {F : Tiles}

def crtFee (n j : ℕ) (T : ℝ) := 2 * closeCost n j T (perCRT n) * √(n:ℝ) +
  4 * n * ((1+log n) * (1+T)^2) * (peak n T)^2

lemma total_joint (h : Layout n F) (ht : 0 ≤ T) :
    ∑ w ∈ F, |joint n w.1 w.2| ≤ crtFee n F.card T := by
  have h0 : 0 ≤ perCRT n := mul_nonneg (mul_nonneg (by norm_num) (log_nn _)) (log_nn _)
  let f (e d : ℕ) := ∑ w ∈ F, |jointError n w.1 w.2 e d|
  have hu (e : ℕ) (he : e ∈ band n) (d : ℕ) (hd : d ∈ band n) :
      f e d ≤ (F.card:ℝ) * perCRT n := by
    refine (sum_le_sum (fun w hw => rough_crt (h.frame hw) he hd)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ ∑ e ∈ band n, ∑ d ∈ band n, f e d := by
      unfold f
      conv_rhs =>
        arg 2
        ext e
        rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun w _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ => ?_)
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ => ?_)
      rw [abs_mul,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le e)).trans (Zero.mob_le d))
    _ ≤ _ := by
      rw [split_boxes n ht,crtFee,two_mul,add_mul]
      refine add_le_add (add_le_add
        (early_rectangle n F.card ht (Subset.refl _) h0 hu)
        (early_rectangle (f:=fun d e => f e d) n F.card ht (late_sub n T) h0
          (fun d hd e he => hu e he d hd))) ?_
      refine (sum_le_sum fun e he => sum_le_sum fun d hd => late_crt h he hd).trans ?_
      simp only [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (lcm_total (by have := h.large;omega : 1 ≤ n) ht) (by positivity)) (by positivity)

def expense (n j : ℕ) (T C : ℝ) := apFee n j T C + apFee n j T C + crtFee n j T

def difference (n : ℕ) (w : ℕ × ℕ) :=
  exactPairs n w.1 w.2 - recoveryValue n w.1 w.2

def variation (n : ℕ) (F : Tiles) := ∑ w ∈ F, |difference n w|

theorem budget (h : Layout n F) (hc : UniformAP C) (ht : 0 ≤ T) :
    variation n F ≤ expense n F.card T C := by
  refine le_trans ?_ (add_le_add (add_le_add (lines h hc ht) (reverse_lines h hc ht))
    (total_joint h ht))
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  rw [difference,exact_relation h.large h.high (h.law.1 _ hw),jointCost]
  exact (abs_sub ..).trans (add_le_add_left (abs_add_le ..) _)

#print axioms total_joint
#print axioms budget

end ZwsAudit.Windows
end
