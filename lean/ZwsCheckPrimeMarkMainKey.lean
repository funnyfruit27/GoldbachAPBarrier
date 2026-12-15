import ZwsCheckPrimeMarkSignedKeys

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

def centerLoad (n l j h k : ℕ) := loadAt n l h k (bin n l j) silent

lemma zero_key_bill (n l j h k : ℕ) :
    |centerLoad n l j h k - totalBin n l j| +
      ∑ b ∈ (allKeys n l j h k).erase silent, |loadAt n l h k (bin n l j) b| =
      totalDrift n l j h k := by
  unfold totalDrift
  rw [← add_sum_erase _ _ (silent_mem n l j h k)]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [drift,ite_eq_right (mem_erase.mp hb).1,sub_zero]

theorem total_transfer (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      |totalBin n l j - (n*centralMass n - 1/4 * capacityAt n)| ≤ ε * capacityAt n := by
  obtain ⟨C,_,h⟩ := Crown.signed_rate g
  have hd : 0 < ε/2 := by positivity
  filter_upwards [primary_grows.eventually (Crown.rate_small C hd),
    primary_grows.eventually (eventually_ge_atTop 30)] with l h1 h2
  filter_upwards [h _ h2] with j hj
  filter_upwards [hj,opportunity_precision hd,eventually_ge_atTop 2] with n ha hb hn ev
  have ht := ha ev _ _ (full n)
  rw [Strip.estimate,total_pair (by omega : 1 ≤ n)] at ht
  have hx := ht.trans (mul_le_mul_of_nonneg_right h1.le (capacity_nonneg hn ev))
  rw [totalBin,abs_le]
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp (hb ev)]

theorem localization (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ h k : ℕ, h+k ≤ l →
        |centerLoad n l j h k - (n*centralMass n - 1/4 * capacityAt n)| +
          ∑ b ∈ (allKeys n l j h k).erase silent, |loadAt n l h k (bin n l j) b| ≤
            ε * capacityAt n := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [joint_small g hd,total_transfer g hd] with l h1 h2
  filter_upwards [h1,h2] with j h3 h4
  filter_upwards [h3,h4] with n ha hb ev m k hm
  have hx := ha ev m k hm
  rw [← zero_key_bill] at hx
  linarith only [hx,hb ev,abs_sub_le (centerLoad n l j m k) (totalBin n l j)
    (n*centralMass n - 1/4 * capacityAt n)]

#print axioms zero_key_bill
#print axioms total_transfer
#print axioms localization

end ZwsAudit.PrimeMark
end
