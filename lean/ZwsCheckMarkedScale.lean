import ZwsCheckMarkedAccuracy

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

def penalty (n Q M : ℕ) :=
  4356 * envelope n ^ 74 * price n (heavy M Q)

lemma higher_cost : ∀ᶠ n : ℕ in atTop, ∀ z α, ScaleFits n z α → ∀ U, tiny z U →
    ∀ Q : ℕ, (Q:ℝ)^(α/2:ℝ) * penalty n Q (modulus U) ≤ log n ^ 102 := by
  let A := (1+Zero.cap) * 3
  have ha : 0 ≤ A := by have := Zero.cap_nn;unfold A;positivity
  filter_upwards [heavy_cost,logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop (A^60))] with n hh hl hu z α ht U hs Q
  have h1 : envelope n ≤ A * log n := by
    have := Zero.cap_nn
    calc
      _ ≤ (1+Zero.cap) * (3 * log n) := mul_le_mul_of_nonneg_left
        (by linarith only [hl]) (by positivity)
      _ = _ := by unfold A;ring
  have h2 : envelope n ^ 60 ≤ log n ^ 62 := by
    refine (pow_le_pow_left₀ (env_nn _) h1 60).trans ?_
    rw [mul_pow,show 62=2+60 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (hu.trans (by nlinarith only [hl])) (by positivity)
  have h3 := hh z α ht U hs Q
  calc
    _ = ((Q:ℝ)^(α/2:ℝ) * (4356 * envelope n ^ 14 *
          price n (heavy (modulus U) Q))) * envelope n ^ 60 := by unfold penalty;ring
    _ ≤ log n ^ 40 * log n ^ 62 := mul_le_mul h3 h2 (by positivity) (by positivity)
    _ = _ := by ring

lemma tail_pay {x : ℝ} (hl : 1 < log n) (hq : 1 ≤ Q) (hs : slack n Q (2*j+91) α)
    (hx : x^2 ≤ (n:ℝ)^2 * penalty n Q M)
    (hc : (Q:ℝ)^(α/2:ℝ) * penalty n Q M ≤ log n ^ 102) :
    x ≤ allowance n j := by
  have h1 : log n ^ (102+2*j) ≤ (Q:ℝ)^(α/2:ℝ) := by
    have h2 : ((102+2*j:ℕ):ℝ) * log (log n) ≤ log Q * (α/2) := by
      unfold slack at hs
      push_cast at hs ⊢
      linarith only [hs]
    have hr := exp_le_exp.mpr h2
    rwa [exp_nat_mul,exp_log (by linarith : 0 < log n),
      ← Real.rpow_def_of_pos (by positivity : (0:ℝ)<Q)] at hr
  have hp : 0 < log n := by linarith
  rw [allowance,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg n)
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < log n ^ 102)
  calc
    _ = log n ^ (102+2*j) * x^2 := by rw [pow_add,mul_comm 2,pow_mul];ring
    _ ≤ (Q:ℝ)^(α/2:ℝ) * ((n:ℝ)^2 * penalty n Q M) :=
      mul_le_mul h1 hx (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm _ ((n:ℝ)^2),mul_comm (log n ^ 102)]
      exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

#print axioms higher_cost
#print axioms tail_pay

end ZwsAudit.Marked
end
