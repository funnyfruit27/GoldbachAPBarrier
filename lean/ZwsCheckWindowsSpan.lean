import ZwsCheckWindowsJoint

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

def breadth (n j : ℕ) : ℝ := max 1 (max (16 * log (log n)) (2 * log j))

lemma breadth_one (n j : ℕ) : 1 ≤ breadth n j := le_max_left _ _

lemma slot_exp (hl : 1 ≤ log n) (j : ℕ) :
    (j:ℝ) * log n ^ 8 ≤ exp (breadth n j) := by
  have hp : 0 < log n := by linarith
  rcases Nat.eq_zero_or_pos j with h|h
  · rw [h,Nat.cast_zero,zero_mul]
    exact (exp_pos _).le
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow]
  have h1 : 16 * log (log n) ≤ breadth n j := le_max_of_le_right (le_max_left ..)
  have h2 : 2 * log j ≤ breadth n j := le_max_of_le_right (le_max_right ..)
  norm_num
  linarith only [h1,h2]

lemma exp_transfer (hl : 1 ≤ log n) (ht : 1 ≤ T)
    (hj : (j:ℝ) * log n ^ 8 ≤ exp T) (hu : u ≤ 8) :
    (j:ℝ) * log n ^ u ≤ exp T * T ^ 6 := by
  calc
    _ ≤ (j:ℝ) * log n ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hu) (by positivity)
    _ ≤ exp T := hj
    _ ≤ _ := le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ ht)

def scale (n : ℕ) (T : ℝ) := n * T ^ 6 / log n ^ 4

lemma early_ap_price (hc : 0 ≤ C) (hl : 1 ≤ log n) (ht : 1 ≤ T)
    (hj : (j:ℝ) * log n ^ 8 ≤ exp T) :
    closeCost n j T (perAP C n) ≤ C * scale n T := by
  have h0 : 0 < log n := by linarith
  have hx := exp_transfer hl ht hj (by decide : 7 ≤ 8)
  rw [closeCost,perAP,apErr,scale]
  calc
    _ = C * (n:ℝ) * ((j:ℝ) * log n^7) / (exp T * log n ^ 4) := by
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    _ ≤ C * (n:ℝ) * (exp T * T ^ 6) / (exp T * log n ^ 4) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
    _ = _ := by field_simp

lemma early_crt_price (hl : 1 ≤ log n) (ht : 1 ≤ T)
    (hj : (j:ℝ) * log n ^ 8 ≤ exp T) :
    2 * closeCost n j T (perCRT n) * √(n:ℝ) ≤ 8 * scale n T := by
  have h0 : 0 < log n := by linarith
  have hx := exp_transfer hl ht hj (by decide : 6 ≤ 8)
  rw [closeCost,perCRT,scale]
  calc
    _ = 8 * (n:ℝ) * ((j:ℝ) * log n^6) / (exp T * log n ^ 4) := by
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    _ ≤ 8 * (n:ℝ) * (exp T * T ^ 6) / (exp T * log n ^ 4) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
    _ = _ := by field_simp

#print axioms slot_exp
#print axioms early_ap_price
#print axioms early_crt_price

end ZwsAudit.Windows
end
