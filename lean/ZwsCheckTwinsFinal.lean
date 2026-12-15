import ZwsCheckTwinsDrop

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem peaks_small (he : 0 < ε) :
    ∃ t : ℕ, 5 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∀ᶠ n : ℕ in atTop, Even n → ∀ a b,
    |total n (clipped n i a b) - total n (modest n i a b)| ≤ ε * capacityAt n := by
  obtain ⟨C,_,hc⟩ := controlled
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (C/ε) (by norm_num : (1:ℝ)<2)
  refine ⟨max t 5,le_max_right ..,?_⟩
  intro i hi
  filter_upwards [cut_large i 0 4,eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hz hn hl ev a b
  rw [pow_zero,mul_one] at hz
  have hu := ht.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (show t ≤ i+1 by omega))
  have h1 := (div_le_iff₀ he).mp hu
  have h2 := capacity_nonneg (by omega : 2 ≤ n) ev
  refine (peak_control (i:=i) hn hl ev hc (by omega) (by exact_mod_cast hz) a b).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h1 h2]

def prediction (n i a b : ℕ) := opportunity n a b + total n (refined n i a b)

theorem approximate (g : Global) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∀ᶠ n : ℕ in atTop,
    Even n → ∀ a b, Piece n a b →
      |exactPairs n a b - prediction n i a b| ≤ ε * capacityAt n := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨r,hr,h⟩ := save_both g he'
  obtain ⟨s,_,hs⟩ := peaks_small he'
  refine ⟨max r s,by omega,?_⟩
  intro i hi
  filter_upwards [h,hs i (by omega),repeat_small i he'] with n ha hb hc ev a b hw
  have h1 := ha ev i (by omega) a b hw
  rw [as_total hw] at h1
  rw [prediction,← sub_sub]
  change |errorAt n a b - _| ≤ _
  refine (abs_sub_le _ (total n (clipped n i a b)) _).trans ?_
  refine le_trans (add_le_add h1 ((abs_sub_le ..).trans (add_le_add (hb ev a b) (hc ev a b hw)))) ?_
  exact le_of_eq (by ring)

#print axioms peaks_small
#print axioms approximate

end ZwsAudit.Twins
end
