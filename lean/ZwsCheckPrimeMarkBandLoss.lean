import ZwsCheckPrimeMarkBandOptimal
import ZwsCheckPrimeMarkBandRate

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

def missedWeight (y p : ℕ) : Prop := twoWeight y p = 0

def outsideLoss (n y : ℕ) := ∑ p ∈ tunedSet n (start n) (stop n),
  if missedWeight y (n-p) then (0:ℝ) else max (-signedValue n p) 0

def savedPlus (n y : ℕ) := ∑ p ∈ tunedSet n (start n) (stop n),
  twoWeight y (n-p) * max (signedValue n p) 0

lemma band_loss_compare (hn : 4096 ≤ n) (ha : activeWindow n y) :
    savedPlus n y - bandSum n (start n) (stop n) y ≤ 102/77 * outsideLoss n y := by
  unfold savedPlus bandSum outsideLoss
  rw [← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := (tunedInfo hn (full n) hp).2.1
  have hh := bounded_two ha (Nat.sub_pos_of_lt h) (Nat.sub_le n p)
  split
  · rename_i hz
    rw [show twoWeight y (n-p) = 0 from hz]
    simp
  rw [← mul_sub]
  have hr : max (signedValue n p) 0 - signedValue n p = max (-signedValue n p) 0 := by
    rcases le_total (signedValue n p) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub]
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_self]
  rw [hr]
  exact mul_le_mul_of_nonneg_right hh.2 (le_max_right ..)

theorem forced_outside (g : Global) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      ∀ y, activeWindow n y →
      77/102 * (capacityAt n / 4 - limitMass n + savedPlus n y - ε * logUnit n A) ≤
        outsideLoss n y := by
  filter_upwards [band_rate g A he,eventually_ge_atTop 4096] with n hs hn ev hc y hy
  have hl : (n:ℝ)*centralMass n ≤ limitMass n :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
  have ht := (abs_le.mp (hs ev y hy)).2
  unfold bandExcess trueExcess at ht
  linarith only [band_loss_compare hn hy,ht,hl]

lemma outside_excludes (hy : 10 ≤ y) (hp : p ∈ ProductBox.picked y n) :
    missedWeight y (n-p) :=
  (bounded_pool hy hp).2

#print axioms band_loss_compare
#print axioms forced_outside
#print axioms outside_excludes

end ZwsAudit.PrimeMark
end
