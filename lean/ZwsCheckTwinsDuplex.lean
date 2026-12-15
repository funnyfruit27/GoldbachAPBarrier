import ZwsCheckTwinsSize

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
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def duplex (n p : ℕ) (f : ℕ → ℝ) := f p * f (n-p)

lemma over_nonneg (n p y : ℕ) : 0 ≤ duplex n p (spanCost y) :=
  mul_nonneg (span_nn ..) (span_nn ..)

def individualPrice (W : Finset ℕ) (p : ℕ) := (2:ℝ)^(hits W p).card

lemma duplex_bound {f : ℕ → ℝ} (h : ∀ p : ℕ, |f p| ≤ individualPrice W p) (n p : ℕ) :
    |duplex n p f| ≤ duplex n p (individualPrice W) := by
  rw [duplex,duplex,abs_mul]
  exact mul_le_mul (h p) (h (n-p)) (abs_nonneg _) ((abs_nonneg _).trans (h p))

lemma band_price (hp : 0 < p) (ht : p < n) (hy : z ≤ y) :
    duplex n p (spanCost y) * duplex n p (individualPrice (later z y)) =
    duplex n p (spanCost z) := by
  rw [duplex,duplex,duplex,mul_mul_mul_comm]
  exact congrArg₂ (· * ·) (span_mul hp hy) (span_mul (Nat.sub_pos_of_lt ht) hy)

lemma within (hp : 0 < p) (hy : z ≤ y) : (hits (later z y) p).card ≤ num p := by
  refine le_trans ?_ (room_le z p)
  rw [room_split hp hy]
  exact card_le_card subset_union_right

lemma retains (hp : 0 < p) (ht : p < n) (hy : z ≤ y) (hs : peak n p ≤ s) :
    duplex n p (packet (retain (later z y) s)) = duplex n p (witness (later z y)) := by
  have ha := (within hp hy).trans ((le_max_left ..).trans hs)
  have hb := (within (Nat.sub_pos_of_lt ht) hy).trans ((le_max_right ..).trans hs)
  rw [duplex,duplex,retain_exact (later_prime z y) ha,retain_exact (later_prime z y) hb]

lemma outer_bound (n z p : ℕ) :
    duplex n p (spanCost z) * |baseValue n (standard n) p| ≤ largeFee n p := by
  rw [duplex,spanCost,spanCost,largeFee,mul_assoc |baseValue n (standard n) p|,mul_comm _ |baseValue n (standard n) p|]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (room_le z p))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (room_le z (n-p))) (by positivity) (by positivity)) (abs_nonneg _)

#print axioms band_price
#print axioms retains
#print axioms outer_bound

end ZwsAudit.Twins
end
