import ZwsCheckAbelMoment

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

lemma many_signs (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ Crown.border n i)
    (h : (1/4-1/16)*capacityAt n ≤ -Crown.whole n i j) (hC : 0 < C)
    (h2 : ∑ p ∈ Crown.common n i j, plain (standard n) p ^ 2 ≤
      C * capacityAt n * Crown.stretch i ^ 2) :
    (1/(64*C))*capacityAt n ≤ (Crown.strong n i j).card * log n ^ 2 * Crown.stretch i ^ 2 := by
  have hc : 0 < capacityAt n := mul_pos (zero_lt_one.trans_le (sigma_ge hn ev)) (by positivity)
  have hs := pow_le_pow_left₀ (by positivity) (Crown.strong_charge hn ev hz h) 2
  have ht := hs.trans ((Crown.strong_square n i j).trans
    (mul_le_mul_of_nonneg_right h2 (by positivity)))
  refine le_of_mul_le_mul_left ?_ (show 0 < C*capacityAt n by positivity)
  calc
    _ = (capacityAt n / 8)^2 := by field_simp; ring
    _ ≤ _ := ht
    _ = _ := by ring

theorem many (g : Global) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      Even n → centralMass n ≤ ZwsAudit.threshold n →
      c * capacityAt n ≤ (Crown.strong n i j).card * log n ^ 2 * Crown.stretch i ^ 2 := by
  obtain ⟨C,hC,hh⟩ := on_common
  refine ⟨1/(64*C),by positivity,?_⟩
  filter_upwards [Crown.deficit g (by norm_num : (0:ℝ) < 1/16)] with i hi
  filter_upwards [hi] with j hj
  filter_upwards [hj,hh i,eventually_ge_atTop 2,Crown.border_eventually i 4]
    with n h1 h2 hn hy ev hm
  exact many_signs hn ev hy (h1 ev hm) hC (h2 ev j)

#print axioms many_signs
#print axioms many

end ZwsAudit.Abel
end
