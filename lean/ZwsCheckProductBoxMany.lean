import ZwsCheckProductBoxUnion

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma part_count (hy : 10 ≤ y)
    (h : ∀ x : ℝ, (y:ℝ) ≤ x → x ≤ (ZwsAudit.box x).card * log x)
    (hr : r ∈ sliceAt y 9) (hs : s ∈ sliceAt y 11) :
    (sizeAt y:ℝ)*(r:ℝ)⁻¹*(s:ℝ)⁻¹ ≤
      (ZwsAudit.box (partAt y r s)).card * log (sizeAt y) := by
  have h2 := (show (y:ℝ) ≤ (y:ℝ)^42 by exact_mod_cast
    (Nat.le_self_pow (by decide : (42:ℕ) ≠ 0) y)).trans (part_low hy hr hs)
  have ht := log_le_log (lt_of_lt_of_le (by positivity) h2) (part_high hr hs)
  refine (le_of_eq ?_).trans ((h _ h2).trans
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)))
  rw [partAt,Nat.cast_mul,div_eq_mul_inv,mul_inv,mul_assoc]

theorem many_products :
    ∀ᶠ y : ℕ in atTop, (sizeAt y:ℝ)/480 ≤ (pool y).card * log (sizeAt y) := by
  filter_upwards [supply_ready] with y hh
  obtain ⟨hy,ht,h⟩ := hh
  have h1 : (1:ℝ)/20 ≤ ∑ r ∈ sliceAt y 9, (r:ℝ)⁻¹ := by
    convert prime_mass hy ht 9 using 1
    norm_num
  have h2 : (1:ℝ)/24 ≤ ∑ s ∈ sliceAt y 11, (s:ℝ)⁻¹ := by
    convert prime_mass hy ht 11 using 1
    norm_num
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by norm_num)
    (by positivity)) (Nat.cast_nonneg (α:=ℝ) (sizeAt y))
  rw [count_pool hy,Nat.cast_sum,sum_mul]
  refine le_trans (le_trans (le_of_eq ?_) h3) ?_
  · ring
  rw [← mul_assoc,mul_sum (sliceAt y 9),sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [Nat.cast_sum,sum_mul,mul_sum]
  exact sum_le_sum fun _ hs => part_count hy h hr hs

#print axioms part_count
#print axioms many_products

end ZwsAudit.ProductBox
end
