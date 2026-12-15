import ZwsCheckPrimeMarkMixedProbe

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

lemma right_price {f : Finset ℕ → ℝ} (hf : ranked f) (hh : 0 < log n)
    (hy : 1 ≤ rightCut n l) (hd : 1 ≤ shortCut n l) (j k : ℕ) :
    |rightSurvey n l j k f - rightTest n l j k f| ≤
      (bin n l j).card*(blendCost (primaryLevel l)*log n) := by
  rw [abs_sub_comm,rightTest,testSum,rightSurvey,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => value_change hf hp hh hy hd k)

lemma right_cut_price (l : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, (bin n l j).card * (blendCost (primaryLevel l)*log n) ≤
      ε * capacityAt n := by
  let i := primaryLevel l
  have hi : 4 ≤ i := by unfold i primaryLevel;omega
  filter_upwards [logNatTop.eventually (eventually_ge_atTop (room i*blendCost i/ε)),
    logNatTop.eventually (eventually_gt_atTop 0),eventually_ge_atTop 2,cut_ge_nat i 4]
    with n h1 hL hn hz ev j
  have hh := kept_price (a:=start n) (b:=stop n) (j:=j) hi hn ev hz
  have hb : 0 ≤ blendCost i := by
    have := Real.log_pos (show (1:ℝ) < 4 by norm_num)
    unfold blendCost;positivity
  have hs := capacity_nonneg hn ev
  rw [div_le_iff₀ he] at h1
  change (kept n i j (start n) (stop n)).card * (blendCost i*log n) ≤ _
  apply le_of_mul_le_mul_right _ hL
  linarith only [mul_le_mul_of_nonneg_right hh hb,mul_le_mul_of_nonneg_right h1 hs]

theorem right_rate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∀ᶠ n : ℕ in atTop, Even n → ∀ k : ℕ, k ≤ l → ∀ f, ranked f →
        |rightSurvey n l j k f| ≤ C*Crown.unitRate (residueLevel l)*capacityAt n := by
  obtain ⟨C,hC,h⟩ := wide_rate g
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 64] with l hl
  have hi : 30 ≤ primaryLevel l := by unfold primaryLevel;omega
  filter_upwards [h _ _ hi (shifted_spare l)] with j hj
  filter_upwards [hj,right_cut_price l (Crown.rate_pos (residueLevel l)),
    cut_ge_nat (midLevel l) 1,cut_ge_nat (secondLevel l) 4,
    logNatTop.eventually (eventually_gt_atTop 0)]
    with n ha hb hy hz hL ev k hk f hf
  obtain ⟨hd,hu,_⟩ := range_short (by omega : 4 ≤ l) hz
  have hx := mixed_bound hf hk hl hL hy hu (ha ev _ _ (full n))
  have ht := (right_price hf hL hy hd j k).trans (hb ev j)
  have hw := abs_sub_le (rightSurvey n l j k f) (rightTest n l j k f) 0
  rw [sub_zero,sub_zero] at hw
  exact hw.trans ((add_le_add ht hx).trans_eq (by rw [← penny l];ring))

#print axioms right_price
#print axioms right_cut_price
#print axioms right_rate

end ZwsAudit.PrimeMark
end
