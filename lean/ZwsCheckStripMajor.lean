import ZwsCheckStripSquare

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

def budget (p : ℕ) := 4 / (p:ℝ)^(3/2:ℝ)

lemma fees {p : ℕ} (hp : p.Prime) :
    majorC p ≤ 2 / (p:ℝ)^(3/2:ℝ) ∧
      majorC (p^2) ≤ 2 / (p:ℝ)^(3/2:ℝ) := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hb : (1:ℝ) ≤ p := by linarith
  have hl : 0 < (p:ℝ)-1 := by linarith
  have hc : 0 < (p:ℝ) := by linarith
  constructor
  · rw [majorC,diffC_first hp,abs_of_pos (by positivity),← div_mul_eq_div_div]
    refine le_trans (b:=2 / (p:ℝ)^(7/4:ℝ)) ?_ ?_
    ·
      rw [show (7/4:ℝ) = 1+3/4 by norm_num, Real.rpow_add hc, Real.rpow_one]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ 2*(p-1:ℝ) by linarith)
        (show 0 ≤ (p:ℝ)^(3/4:ℝ) by positivity)]
    · exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
       (Real.rpow_le_rpow_of_exponent_le hb (by norm_num)))
  · rw [majorC,diffC_second hp,abs_neg,abs_of_pos (by positivity),Nat.cast_pow,
      ← Real.rpow_natCast_mul hc.le, Nat.cast_ofNat,show (2:ℝ)*(3/4)=3/2 by norm_num]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hl).mpr (by linarith)) (by positivity)

lemma factor_cap (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p^k).divisors, majorC d ≤ Real.exp (budget p) := by
  rw [Nat.divisors_prime_pow hp,sum_map]
  change (∑ j ∈ range (k+1), majorC (p^j)) ≤ _
  have he : (∑ j ∈ range (k+1), majorC (p^j)) ≤ ∑ j ∈ range 3, majorC (p^j) := by
    calc
      _ ≤ ∑ j ∈ range (k+3), majorC (p^j) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => majorC_nn _
      _ = ∑ j ∈ range 3, majorC (p^j) := by
        symm
        refine sum_subset (range_mono (by omega)) ?_
        exact fun _ _ hj => majorC_end hp (le_of_not_gt fun t => hj (mem_range.mpr t))
  refine he.trans (le_trans ?_ (Real.add_one_le_exp _))
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,majorC_one,budget]
  obtain ⟨ha,hb⟩ := fees hp
  rw [show (4:ℝ) = 2+2 by norm_num, add_div]
  linarith

#print axioms factor_cap

end ZwsAudit.Strip
end
