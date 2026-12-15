import ZwsCheckAbelPuncture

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

def demand (z a p : ℕ) :=
  (if p ≤ z then 2*primeWeight p else 0) +
  (if p ∈ a.primeFactors then 2/(z:ℝ)*log p else 0) +
  2/(z:ℝ)*primeWeight p

lemma local_demand (hz : 4 ≤ z) (ha : 1 ≤ a) (hp : p.Prime) (X : ℕ) :
    |primeWeight p * adjust (Crown.screen z*a) X p| ≤ demand z a p := by
  have hu := wt_nn p
  have hv : 0 ≤ 2/(z:ℝ) * log p := mul_nonneg (by positivity) (log_nn _)
  have hw : 0 ≤ 2/(z:ℝ) * primeWeight p := by positivity
  rw [abs_mul,abs_of_nonneg hu,demand]
  by_cases hs : p ≤ z
  · rw [ite_eq_left hs]
    have he := mul_le_mul_of_nonneg_left (adjust_two hp (Crown.screen z*a) X) hu
    split <;> linarith
  rw [ite_eq_right hs,zero_add]
  have h1 := lt_of_not_ge hs
  by_cases hd : p ∈ a.primeFactors
  · rw [ite_eq_left hd]
    refine le_trans (mul_le_mul_of_nonneg_left (adjust_two hp _ _) hu) (le_trans ?_ (le_add_of_nonneg_right hw))
    rw [primeWeight,mul_comm (2/(z:ℝ))]
    calc
      _ = log p * (2/(p:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h1.le)) (log_nn _)
  rw [ite_eq_right hd,zero_add,mul_comm (2/(z:ℝ))]
  have h2 : ¬p ∣ Crown.screen z*a := by
    intro hdv
    rcases hp.dvd_mul.mp hdv with ht|ht
    · exact hs (Crown.screen_bound _ _ hp ht)
    exact hd (Nat.mem_primeFactors.mpr ⟨hp,ht,by omega⟩)
  exact mul_le_mul_of_nonneg_left ((adjust_free hp h2 X).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h1.le))) hu

#print axioms local_demand

end ZwsAudit.Abel
end
