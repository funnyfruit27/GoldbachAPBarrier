import ZwsCheckPrimeMarkBins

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

def driftSign (n l j h k : ℕ) : Reader :=
  fun U V => if 0 ≤ drift n l j h k (U,V) then 1 else -1

lemma sign_rated (n l j h k : ℕ) : rated (driftSign n l j h k) := by
  intro U V
  unfold driftSign
  split <;> norm_num

lemma self_sign (n l j h k : ℕ) :
    totalDrift n l j h k =
    |survey n l j h k (driftSign n l j h k) -
      driftSign n l j h k ∅ ∅ * totalBin n l j| := by
  have hn : 0 ≤ totalDrift n l j h k := sum_nonneg fun _ _ => abs_nonneg _
  have he : (∑ b ∈ allKeys n l j h k,
      driftSign n l j h k b.1 b.2 * drift n l j h k b) = totalDrift n l j h k := by
    refine sum_congr rfl fun b _ => ?_
    simp only [driftSign,Prod.mk.eta]
    split
    · rename_i hh;rw [one_mul,abs_of_nonneg hh]
    rename_i hh
    rw [neg_one_mul,abs_of_neg (lt_of_not_ge hh)]
  rw [← drift_dual,he,abs_of_nonneg hn]

theorem joint_total (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∀ᶠ n : ℕ in atTop, Even n → ∀ h k : ℕ, h+k ≤ l →
        totalDrift n l j h k ≤ C*Crown.unitRate (residueLevel l)*capacityAt n := by
  obtain ⟨C,hC,h⟩ := survey_rate g
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj] with n ha ev m k hb
  rw [self_sign]
  exact ha ev m k hb _ (sign_rated n l j m k)

theorem joint_small (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∀ᶠ n : ℕ in atTop, Even n → ∀ h k : ℕ, h+k ≤ l →
        totalDrift n l j h k ≤ ε*capacityAt n := by
  filter_upwards [survey_small g he] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj] with n ha ev m k hb
  rw [self_sign]
  exact ha ev m k hb _ (sign_rated n l j m k)

lemma nonempty_bins (n l j h k : ℕ) :
    ∑ b ∈ (allKeys n l j h k).erase silent, |loadAt n l h k (bin n l j) b| ≤
      totalDrift n l j h k := by
  have hs := add_sum_erase (allKeys n l j h k) (fun b => |drift n l j h k b|)
    (silent_mem n l j h k)
  unfold totalDrift
  rw [← hs]
  refine le_add_of_nonneg_of_le (abs_nonneg _) (le_of_eq (sum_congr rfl fun b hb => ?_))
  rw [drift,ite_eq_right (mem_erase.mp hb).1,sub_zero]

#print axioms sign_rated
#print axioms self_sign
#print axioms joint_total
#print axioms joint_small
#print axioms nonempty_bins

end ZwsAudit.PrimeMark
end
