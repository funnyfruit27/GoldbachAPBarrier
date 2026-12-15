import ZwsCheckTwinsPoint

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def capacityAt (n : ℕ) := sigma n * n

lemma capacity_nonneg (hn : 2 ≤ n) (ev : Even n) : 0 ≤ capacityAt n :=
  mul_nonneg (zero_le_one.trans (sigma_ge hn ev)) (Nat.cast_nonneg n)

def largeFee (n p : ℕ) :=
  |baseValue n (standard n) p| * (2:ℝ)^num p * (2:ℝ)^num (n-p)

lemma compare_point (hn : 4096 ≤ n) (hl : 1 ≤ log n) (hp : 0 < p) (ht : p ≤ n)
    (hi : i ≤ peak n p) :
    (2:ℝ)^i * largeFee n p ≤ factorFee * log n ^ 2 * (32:ℝ)^peak n p := by
  have ha : num p ≤ peak n p := le_max_left ..
  have hb : num (n-p) ≤ peak n p := le_max_right ..
  have hc := (point_cost hn hl hp ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ha)
       (mul_nonneg fee_nonneg (sq_nonneg _)))
  unfold largeFee
  have hf := fee_nonneg
  refine le_trans (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
    (mul_le_mul (mul_le_mul hc (pow_le_pow_right₀ (by norm_num) ha) (by positivity) (by positivity))
      (pow_le_pow_right₀ (by norm_num) hb) (by positivity) (by positivity))
    (by positivity) (by positivity)) ?_
  rw [show (32:ℝ) = 2*(4*2*2) by norm_num,mul_pow (2:ℝ) _,mul_pow ((4:ℝ)*2) _,mul_pow (4:ℝ) _]
  exact le_of_eq (by ring)

theorem weighted_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ {n z i : ℕ}, 4096 ≤ n → 1 ≤ log n → Even n → 4 ≤ z → z^12 ≤ n →
      ∀ U : Finset ℕ, (∀ p ∈ U, both n z p) → (∀ p ∈ U, i ≤ peak n p) →
        (2:ℝ)^i * ∑ p ∈ U, largeFee n p ≤ K * capacityAt n * (log n / log z) ^ 1026 := by
  obtain ⟨K,hK,h⟩ := peak_power 32 (by decide)
  have hf := fee_nonneg
  refine ⟨26 * (1+factorFee) * K,by positivity,?_⟩
  intro n z i hn hl ev hz hy U hg hi
  have hn2 : 2 ≤ n := by omega
  have hx := h hn2 ev hz hy U hg
  rw [show (32:ℕ)^2 = 1024 by decide,Nat.cast_ofNat] at hx
  rw [mul_sum]
  refine (sum_le_sum (fun p hp => compare_point hn hl (hg p hp).1 (hg p hp).2.1.le (hi p hp))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  have hv := capacity_nonneg hn2 ev
  have hw := (log_nn n)
  have ht := log_nn z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one : factorFee ≤ 1 + factorFee)
      (by norm_num : (0:ℝ) ≤ 26)) hK.le) hv) (by positivity))
  rw [show (1026:ℕ) = 1024 + 2 by decide,pow_add,div_pow (log n) (log z) 2]
  unfold scale capacityAt
  exact le_of_eq (by ring)

#print axioms compare_point
#print axioms weighted_tail

end ZwsAudit.Twins
end
