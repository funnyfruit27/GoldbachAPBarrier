import ZwsCheckSweepLate

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def maxSignal (i : ℕ) := (4:ℝ)^depthAt i

lemma positive_signal (i : ℕ) : 0 < maxSignal i := by unfold maxSignal;positivity

lemma test_cap (hf : Allowed n i k F) (hd : disk F w) (hp : p ∈ modest n i a b) :
    |testAt F w n p| ≤ maxSignal i := by
  obtain ⟨hh,ht⟩ := mem_filter.mp hp
  have hm := (mem_filter.mp hh).2
  refine (test_price hf hd hm.1 hm.2.1).trans ?_
  have h1 := (room_le (cut n i) p).trans ((le_max_left ..).trans ht)
  have h2 := (room_le (cut n i) (n-p)).trans ((le_max_right ..).trans ht)
  rw [duplex,spanCost,spanCost,maxSignal,show (4:ℝ) = 2*2 by norm_num,mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) h1)
    (pow_le_pow_right₀ (by norm_num) h2) (by positivity) (by positivity)

def combined (i : ℕ) := maxSignal i * tariff i

lemma combined_pos (i : ℕ) : 0 < combined i := mul_pos (positive_signal i) (tariff_pos i)

lemma sample_bound (hn : 4096 ≤ n) (hl : 1 ≤ log n) (hw : Piece n a b)
    (hf : Allowed n i k F) (hd : disk F w) (h1 : V ⊆ U) (h2 : U ⊆ modest n i a b) :
    |signedTest F w n U - signedTest F w n V| ≤
      (U \ V).card * log n ^ 2 * combined i := by
  refine (remove_test h1 F w n).trans ?_
  have hc := positive_signal i
  have hh : ∀ p ∈ U \ V, |testAt F w n p * baseValue n (standard n) p| ≤
      log n ^ 2 * combined i := by
    intro p hp
    have ht := h2 (Finset.mem_sdiff.mp hp).1
    rw [abs_mul]
    exact (mul_le_mul (test_cap hf hd ht) (at_most hn hl hw ht)
      (abs_nonneg _) hc.le).trans_eq (by unfold combined;ring)
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]

#print axioms sample_bound

end ZwsAudit.Sweep
end
