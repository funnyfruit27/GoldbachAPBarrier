import ZwsCheckMarkedMoment

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def debris (M Q m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, if Q < d^2 ∧ d ∣ M then tau d else 0

lemma debris_nn (M Q m : ℕ) : 0 ≤ debris M Q m :=
  sum_nonneg fun d _ => by split <;> first | exact tau_nn d | exact le_rfl

lemma debris_sq (M Q m : ℕ) :
    debris M Q m ^ 2 ≤ tally (heavy M Q) m * tau m := by
  have h := sum_mul_sq_le_sq_mul_sq m.divisors
    (fun d => if Q < d^2 ∧ d ∣ M then tau d else 0) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right (sum_le_sum fun d _ => ?_) (by positivity))
  unfold heavy
  split <;> simp

lemma debris_total (hn : 1 ≤ n) (M Q : ℕ) :
    ∑ m ∈ Icc 1 n, debris M Q m ^ 2 ≤ n * (price n (heavy M Q) * envelope n ^ 2) :=
  (sum_le_sum (fun m _ => debris_sq M Q m)).trans (weighted_tau hn _ (heavy_nn _ _))

lemma raw_scaled {f : ℕ → ℝ} (hf : ∀ e, |f e| ≤ C) (d : ℕ) :
    |Tune.raw d f| ≤ C * tau d := by
  unfold Tune.raw
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ d.divisors, C := by
      refine sum_le_sum fun e _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _)).trans (hf e)
    _ = _ := by rw [sum_const,nsmul_eq_mul,tau,mul_comm]

lemma mask_size {f : ℕ → ℝ} (hf : ∀ e, |f e| ≤ C) (M Q e : ℕ) :
    |mask M Q f e| ≤ C * tau e := by
  have hh : 0 ≤ C := (abs_nonneg _).trans (hf 1)
  rw [mask]
  split
  · exact raw_scaled hf e
  rw [abs_zero];exact mul_nonneg hh (tau_nn _)

lemma stencil_accuracy {f : ℕ → ℝ} (hf : ∀ e, |f e| ≤ C) (hm : 1 ≤ m) (M Q : ℕ) :
    |f (m.gcd M) - stencil Q (mask M Q f) m| ≤ C * debris M Q m := by
  rw [pattern_exact hm,tally,debris,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ => ?_)
  unfold Rougher.entry
  split
  · exact raw_scaled hf e
  simp

#print axioms debris_total
#print axioms raw_scaled
#print axioms stencil_accuracy

end ZwsAudit.Marked
end
