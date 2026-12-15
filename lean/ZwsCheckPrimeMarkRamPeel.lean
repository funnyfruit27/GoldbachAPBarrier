import ZwsCheckPrimeMarkRamLarge
import ZwsCheckPrimeMarkRamModes

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def lossLarge (n s q : ℕ) := if allLow n q then 0 else ramLoss n s q
def outerPrimeFee (n s p : ℕ) := if tunedCut n < p ∧ p.Prime then ramLoss n s p else 0

lemma prime_fee_nn (n s p : ℕ) : 0 ≤ outerPrimeFee n s p := by
  unfold outerPrimeFee
  split
  · exact ram_loss_nn ..
  exact le_rfl

lemma large_dominates (n s : ℕ) (hq : 0 < q) :
    lossLarge n s q ≤ ∑ p ∈ q.divisors, outerPrimeFee n s p * ramLoss n s (q/p) := by
  have hn (p : ℕ) (_ : p ∈ q.divisors) : 0 ≤ outerPrimeFee n s p * ramLoss n s (q/p) :=
    mul_nonneg (prime_fee_nn ..) (ram_loss_nn ..)
  rw [lossLarge]
  split
  · exact sum_nonneg hn
  rename_i hh
  unfold allLow at hh
  push Not at hh
  obtain ⟨p,hp,hv,ht⟩ := hh
  refine le_trans ?_ (single_le_sum hn (Nat.mem_divisors.mpr ⟨hv,hq.ne'⟩))
  rw [outerPrimeFee,ite_eq_left (show tunedCut n < p ∧ p.Prime from ⟨ht,hp⟩)]
  have hu := loss_peel hp (Nat.div_pos (Nat.le_of_dvd hq hv) hp.pos) n s
  rwa [Nat.mul_div_cancel' hv] at hu

lemma big_frequencies (hn : 1 ≤ n) (s : ℕ) :
    (tunedCut n:ℝ) * ∑ q ∈ Icc 1 n, lossLarge n s q ≤
      2^s * (4 * envelope n) * envelope n ^ (2^s + 2^s) := by
  have hh := by_factors n (fun p r => outerPrimeFee n s p * ramLoss n s r)
    (fun p r => mul_nonneg (prime_fee_nn ..) (ram_loss_nn ..))
  simp only [← mul_sum,← sum_mul] at hh
  have hu := (sum_le_sum (fun q (hq : q ∈ Icc 1 n) =>
    large_dominates n s (mem_Icc.mp hq).1)).trans hh
  have h0 := large_prime_total hn s (tunedCut n)
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,show (∑ p ∈ Icc 1 n, outerPrimeFee n s p) =
    ∑ p ∈ outerPrimes (tunedCut n) n, ramLoss n s p by rw [outerPrimes,sum_filter];rfl]
  have hv := env_nn n
  exact mul_le_mul h0 (harmonic_price hn s) (sum_nonneg fun _ _ => ram_loss_nn ..) (by positivity)

lemma combined_weight (hn : 1 ≤ n) (hz : dilation n ≤ tunedCut n) (s : ℕ) :
    dilation n * (∑ q ∈ Icc 1 n, ramLoss n s q / modeGain n q) ≤
      (1 + 2^s * (4 * envelope n)) * envelope n ^ (2^s + 2^s) := by
  have h1 := harmonic_price hn s
  have h2 := big_frequencies hn s
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  have hh := ram_loss_nn n s q
  by_cases h : allLow n q
  · rw [lossLarge,ite_eq_left h,modeGain,ite_eq_left h,
      mul_div_cancel₀ _ (dilation_pos n).ne',mul_zero,add_zero]
  rw [lossLarge,ite_eq_right h,modeGain,ite_eq_right h,div_one]
  exact (mul_le_mul_of_nonneg_right hz hh).trans (le_add_of_nonneg_left hh)

#print axioms prime_fee_nn
#print axioms large_dominates
#print axioms big_frequencies
#print axioms combined_weight

end ZwsAudit.PrimeMark
end
