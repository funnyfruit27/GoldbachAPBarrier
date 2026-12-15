import ZwsCheckPrimeMarkExtendAxis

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

def outerPrimes (R E : ℕ) := (Icc 1 E).filter fun q => R < q ∧ q.Prime

lemma outerPrimes_size (R E : ℕ) : (outerPrimes R E).card ≤ E := by
  have hh : outerPrimes R E ⊆ Icc 1 E := filter_subset ..
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hh

lemma outerPrimes_exceptions (hn : 1 ≤ n) (R E : ℕ) :
    ∑ q ∈ outerPrimes R E, divides q n ≤ 2 * log n := by
  let V := (outerPrimes R E).filter fun q => q ∣ n
  have hs : V ⊆ n.primeFactors := fun q h => Nat.mem_primeFactors.mpr
    ⟨(mem_filter.mp (mem_filter.mp h).1).2.2,(mem_filter.mp h).2,(show 0 < n from hn).ne'⟩
  have hu := Sieve.log_dvd hn hs
  simp only [divides,← sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have h := log_order (Nat.prime_of_mem_primeFactors (hs hq)).two_le
  simp only [Nat.cast_ofNat] at h
  linarith only [Real.log_two_gt_d9,h]

lemma outerPrimes_sum (hn : 1 ≤ n) (he : E ≤ n) (R : ℕ) :
    ∑ q ∈ outerPrimes R E, sparseCharge n q ≤ 4 * envelope n := by
  have hh := (sum_le_sum_of_subset_of_nonneg
    (f:=fun q : ℕ => (q:ℝ)⁻¹) (show outerPrimes R E ⊆ Icc 1 E from filter_subset ..)
    (fun _ _ _ => by positivity)).trans (Balance.inverse_sum hn he)
  simp only [sparseCharge,div_eq_mul_inv,sum_add_distrib,← mul_sum]
  linarith only [hh,outerPrimes_exceptions hn R E,env_big n]

lemma outerPrimes_decay (hn : 1 ≤ n) (he : E ≤ n) (R : ℕ) :
    (R:ℝ) * ∑ q ∈ outerPrimes R E, sparseCharge n q * (q:ℝ)⁻¹ ≤ 4 * envelope n := by
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (outerPrimes_sum hn he R)
  intro q hq
  have hh := (mem_filter.mp hq).2.1
  have hp : 0 < (q:ℝ) := by exact_mod_cast (mem_filter.mp hq).2.2.pos
  rw [← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ hp,mul_comm (R:ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh.le) (sparse_nn ..)

lemma spill_total (hn : 1 ≤ n) (hd : D ≤ n) (he : E ≤ n) (R K : ℕ) :
    (R:ℝ) * (∑ r ∈ Icc 1 D, ∑ q ∈ outerPrimes R E, spill n K r q) ≤
      16 * (K:ℝ)^2 * envelope n ^ 2 := by
  have hs : ∀ r q, spill n K r q =
      4*(K:ℝ)^2 * ((r:ℝ)⁻¹ * (sparseCharge n q * (q:ℝ)⁻¹)) := by
    intros
    simp only [spill,div_eq_mul_inv,mul_inv]
    ring
  have hj := (Balance.inverse_sum hn hd).trans (env_big n)
  have hu := mul_le_mul hj (outerPrimes_decay hn he R)
    (by have ht := fun q => sparse_nn n q
        exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun q _ =>
          mul_nonneg (ht q) (by positivity))) (env_nn n)
  have hw := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 4*K^2)
  simp only [hs,← mul_sum,← sum_mul]
  linarith only [hw]

#print axioms outerPrimes_size
#print axioms outerPrimes_exceptions
#print axioms outerPrimes_sum
#print axioms outerPrimes_decay
#print axioms spill_total

end ZwsAudit.PrimeMark
end
