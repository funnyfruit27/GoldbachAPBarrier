import ZwsCheckAbelEnergy

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma log_product (M : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    Zero.clean M (a*d) * log (a*d:ℕ) / (a*d:ℕ) =
      Zero.clean M a / a * (log a * (Zero.clean (M*a) d / d) +
        Zero.clean (M*a) d / d * log d) := by
  rw [separate_clean,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  ring

theorem one_column (ha : 1 ≤ a) (z Q : ℕ) :
    columnAt (coefAt z true) Q a = Zero.clean (Crown.screen z) a / a *
      (log a * sm (Crown.screen z*a) (Q/a) + firstLog (Crown.screen z*a) (Q/a)) := by
  have he := multiple_sum ha Q (fun x => coefAt z true x / x)
  rw [multiples,sum_filter] at he
  rw [columnAt]
  simp only [ray]
  rw [he,sm,harmonicSum,firstLog,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [coefAt,gainAt,ite_eq_left rfl]
  exact log_product _ ha (mem_Icc.mp hd).1

lemma column_abs (ha : a ∈ words z Q) (hQ : Q ≤ n) :
    (a.totient:ℝ) * columnAt (coefAt z true) Q a ^ 2 ≤
      (a:ℝ)⁻¹ * (2 * log n ^ 2 * intensity z Q a + 2 * firstLog (Crown.screen z*a) (Q/a)^2) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (in_word ha)
  have hu := log_order (h2.trans hQ)
  have hh : ∀ x y : ℝ, (log a*x+y)^2 ≤ 2*log n^2*x^2+2*y^2 := by
    intro x y
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (log_nn a) hu 2) (sq_nonneg x)
    nlinarith only [h,sq_nonneg (log a*x-y)]
  have ht : (a.totient:ℝ) ≤ a := by exact_mod_cast Nat.totient_le a
  have hb := pow_le_pow_left₀ (abs_nonneg _) (clean_small (Crown.screen z) a) 2
  rw [sq_abs,one_pow] at hb
  rw [one_column h1,mul_pow,div_pow]
  refine (mul_le_mul ht (mul_le_mul (div_le_div_of_nonneg_right hb (sq_nonneg _))
    (hh _ _) (sq_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  unfold intensity
  field_simp

#print axioms one_column
#print axioms column_abs

end ZwsAudit.Abel
end
