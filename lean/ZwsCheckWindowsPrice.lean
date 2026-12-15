import ZwsCheckWindowsSpan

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

lemma late_ap_price (n : ℕ) (ht : 1 ≤ T) :
    5 * n * (Zero.cap * (1+T)) * peak n T ≤ 320 * Zero.cap * scale n T := by
  have ht' : 0 ≤ T := zero_le_one.trans ht
  have hc := Zero.cap_nn
  calc
    _ ≤ 5 * n * (Zero.cap * (2*T)) * peak n T := by
      have h0 : 0 ≤ peak n T := by unfold peak; positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [ht]) hc)
          (by positivity)) h0
    _ = _ := by unfold peak scale; ring

lemma late_crt_price (hl : 1 ≤ log n) (ht : 1 ≤ T) (hu : T ^ 6 ≤ log n ^ 3) :
    4 * n * ((1+log n) * (1+T)^2) * (peak n T)^2 ≤ 32768 * scale n T := by
  have ht' : 0 ≤ T := zero_le_one.trans ht
  have hl' : 0 < log n := by linarith
  calc
    _ ≤ 4 * n * ((2*log n) * (2*T)^2) * (peak n T)^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith only [hl])
          (pow_le_pow_left₀ (by positivity) (by linarith only [ht]) _) (by positivity)
          (by positivity)) (by positivity)) (by positivity)
    _ = 32768 * scale n T * (T^6 / log n ^ 3) := by
      unfold peak scale
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by unfold scale; positivity)
      ((div_le_one (by positivity)).mpr hu)

def constant (C : ℝ) := 2*C + 640*Zero.cap + 32776

lemma constant_pos (hc : 0 ≤ C) : 0 < constant C := by
  have := Zero.cap_nn
  unfold constant
  positivity

theorem price (hc : 0 ≤ C) (hl : 1 ≤ log n) (ht : 1 ≤ T)
    (hj : (j:ℝ) * log n ^ 8 ≤ exp T) (hu : T ^ 6 ≤ log n ^ 3) :
    expense n j T C ≤ constant C * scale n T := by
  have h1 := add_le_add (early_ap_price hc hl ht hj) (late_ap_price n ht)
  have h2 := add_le_add (early_crt_price hl ht hj) (late_crt_price hl ht hu)
  exact (add_le_add (add_le_add h1 h1) h2).trans_eq (by unfold constant; ring)

theorem variation_bound {F : Tiles} (h : Layout n F) (hc : UniformAP C)
    (hu : breadth n F.card ^ 6 ≤ log n ^ 3) :
    variation n F ≤ constant C * scale n (breadth n F.card) := by
  have hl : 1 ≤ log n := by linarith [h.high]
  have ht := breadth_one n F.card
  exact (budget h hc (zero_le_one.trans ht)).trans
    (price hc.1.le hl ht (slot_exp hl _) hu)

#print axioms late_ap_price
#print axioms late_crt_price
#print axioms price
#print axioms variation_bound

end ZwsAudit.Windows
end
