import ZwsCheckStripIdentity

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def signedC (u : ℕ) := diffC u / u

@[simp] lemma signedC_one : signedC 1 = 1 := by simp [signedC]

lemma signedC_mul (h : a.Coprime b) : signedC (a*b) = signedC a * signedC b := by
  rw [signedC,signedC,signedC,diffC_mul.map_mul_of_coprime h,Nat.cast_mul,div_mul_div_comm]

lemma square_sum (hn : 1 ≤ n) : ∑ d ∈ (n^2).divisors, signedC d = 1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k hp hk =>
    have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    rw [← pow_mul,Nat.divisors_prime_pow hp,sum_map]
    change (∑ j ∈ range (k*2+1), signedC (p^j)) = _
    suffices (∑ j ∈ range (k*2+1), signedC (p^j)) = ∑ j ∈ range 3, signedC (p^j) by
      rw [this]
      simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,
        signedC,diffC_first hp,diffC_second hp,Nat.cast_pow,diffC_one,
        div_one]
      field_simp
      ring
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro j _ hj
    rw [signedC,diffC_end hp (le_of_not_gt fun t => hj (mem_range.mpr t)),zero_div]
  | coprime a b ha hb h ia ib =>
    have h0 : signedC 0 = 0 := by simp [signedC]
    rw [mul_pow,over_divisors h0 signedC_one signedC_mul
      ((h.pow_left 2).pow_right 2),ia (by omega),ib (by omega),one_mul]

def majorC (u : ℕ) := |diffC u| / (u:ℝ)^(3/4:ℝ)

@[simp] lemma majorC_one : majorC 1 = 1 := by simp [majorC]

lemma majorC_nn (n : ℕ) : 0 ≤ majorC n := by unfold majorC; positivity

lemma majorC_mul (h : a.Coprime b) : majorC (a*b) = majorC a * majorC b := by
  rw [majorC,majorC,majorC,diffC_mul.map_mul_of_coprime h,Nat.cast_mul,abs_mul,
    Real.mul_rpow (by positivity) (by positivity),div_mul_div_comm]

lemma majorC_end (hp : p.Prime) (hj : 3 ≤ j) : majorC (p^j) = 0 := by
  rw [majorC,diffC_end hp hj,abs_zero,zero_div]

#print axioms square_sum
#print axioms majorC_mul

end ZwsAudit.Strip
end
