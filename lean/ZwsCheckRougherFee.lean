import ZwsCheckRougherRows

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope
open scoped Topology
open ZwsAudit.Hinge hiding band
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def screenFee (n Q : ℕ) (C : ℝ) := Q * (testCharge n Q C * (2*log n))

lemma toll_one (n : ℕ) : 1 ≤ toll n :=
  by unfold toll;linarith only [env_one n]

lemma test_nn (h : Ready n Q C T) : 0 ≤ testCharge n Q C := by
  have := h.ap.1
  have := env_nn n
  unfold testCharge testCost toll apErr
  positivity

lemma screen_payment (h : Ready n Q C T) (a b : ℕ) :
    screenFee n Q C ≤ toll n * bill n a b Q C T := by
  have hp := h.ap.1
  have ht := h.nn
  have ht' := toll_one n
  have ht0 : 0 ≤ toll n := by linarith
  have hv := env_one n
  have hv' := env_big n
  have hs : (Q:ℝ)*(2*log n) ≤ ((8*Q:ℕ):ℝ) * envelope n ^ 2 := by
    push_cast
    rw [mul_comm 8, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h2 : C * apErr n ≤ toll n * (C * apErr n) :=
    le_mul_of_one_le_left (by unfold apErr;positivity) ht'
  have he : 0 ≤ length a b * T := by unfold length;positivity
  rw [screenFee,← mul_assoc,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hs (test_nn h)).trans ?_
  rw [testCharge,add_comm]
  refine (mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (toll n * testCost n Q)))
    (by positivity)).trans ?_
  rw [bill]
  rw [mul_add (toll n) _ (length a b * T)]
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg ht0 he))
  exact le_of_eq (by unfold testCost; ring)

lemma payment (h : Ready n Q C T) (a b : ℕ) :
    toll n * bill n a b Q C T + screenFee n Q C ≤ fee n * bill n a b Q C T := by
  refine (add_le_add le_rfl (screen_payment h a b)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold fee;nlinarith [sq_nonneg (toll n)])
    (h.cost_nn a b)

#print axioms screen_payment
#print axioms payment

end ZwsAudit.Rougher
end
