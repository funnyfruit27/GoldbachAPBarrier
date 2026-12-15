import ZwsCheckPrimeMarkBoundC
import ZwsCheckPrimeMarkVariable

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

def bandCost (n i v D B p : ℕ) := (64:ℝ)^B *
  (revenue n (cut n i) (cut n v) D p * log n ^ 2)

lemma power_cap (hx : node n i p) (h : num p ≤ B) (D : ℕ) :
    |plain D p| ≤ (2:ℝ)^B * log n := by
  have ht := rad_tau hx.1
  rw [show radical p = p from Nat.prod_primeFactors_of_squarefree hx.2.2.2.1] at ht
  have hv := ht.trans (pow_le_pow_right₀ (by norm_num) h)
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hv (log_nn _)))
  rw [tau,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _)).trans ?_
  split
  · have hu := log_order (Nat.le_of_dvd hx.1 (Nat.dvd_of_mem_divisors hd))
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (sub_le_self _ (log_nn d)).trans (log_order hx.2.1)
  rw [abs_zero]
  exact log_nn _

lemma has_middle (hu : D ≤ Q) (h : plain Q p * plain D p < 0) :
    ∃ d ∈ p.divisors, D < d ∧ d ≤ Q := by
  by_contra! h0
  have he : plain Q p = plain D p := by
    refine sum_congr rfl fun d hd => ?_
    by_cases hx : d ≤ D
    · rw [ite_eq_left (hx.trans hu),ite_eq_left hx]
    rw [ite_eq_right (not_le.mpr (h0 d hd (not_le.mp hx))),ite_eq_right hx]
  rw [he,← sq] at h
  exact h.not_ge (sq_nonneg _)

lemma cover_negative (hg : Twins.both n (cut n i) p) (hp : node n i p) (hb : num p ≤ B)
    (hx : 0 < cut n v) (ht : cut n v^B ≤ D) (hD : D ≤ standard n) :
    -interaction n D false p ≤ bandCost n i v D B p := by
  have hc : 0 ≤ bandCost n i v D B p :=
    mul_nonneg (by positivity) (mul_nonneg (revenue_nn ..) (sq_nonneg _))
  by_cases h : 0 ≤ interaction n D false p
  · exact (neg_nonpos.mpr h).trans hc
  obtain ⟨d,hd,hu,hm⟩ := has_middle (p:=p) hD (not_le.mp h)
  have he := high_revenue hg hp.2.2.2.1 hb hx ht hD (Nat.dvd_of_mem_divisors hd) hu hm
  refine (neg_le_abs _).trans ?_
  rw [interaction,show atSide false n p=p by rfl,abs_mul]
  refine (mul_le_mul (power_cap hp hb _) (power_cap hp hb _) (abs_nonneg _)
    (mul_nonneg (by positivity) (log_nn _))).trans ?_
  have hh := mul_le_mul_of_nonneg_left he
    (sq_nonneg ((2:ℝ)^B * log n))
  rw [mul_one,sq] at hh
  refine hh.trans_eq ?_
  rw [bandCost,show (64:ℝ)^B = (2:ℝ)^B*2^B*16^B by rw [← mul_pow,← mul_pow];norm_num]
  ring

#print axioms power_cap
#print axioms has_middle
#print axioms cover_negative

end ZwsAudit.PrimeMark
end
