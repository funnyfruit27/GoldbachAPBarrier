import ZwsCheckPrimeMarkKeyCap
import ZwsCheckPrimeMarkGranular
import ZwsCheckPrimeMarkIsolate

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

lemma paid_cap (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) (h k : ℕ) (δ : ℝ) :
    paid n l j h k u δ * (cut n (primaryLevel l):ℝ)^k ≤
      (matched n l j h k u δ).card * (n * log n^2) := by
  rw [paid,sum_mul,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  exact reward_cap hy hj hz hu (mem_filter.mp hb).1

theorem many_matched (g : Global) (hd : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ h k : ℕ, 0 < k → h+k ≤ l → ∀ u : ℕ, u ≤ 15*l →
        firstConst/2 * 2^u * sigma n * (cut n (primaryLevel l):ℝ)^k ≤
          (matched n l j h k u δ).card * log n^2 := by
  have hc := firstConst_pos
  filter_upwards [mass_matched g hd (by positivity : 0 < firstConst/2)] with l hl
  filter_upwards [hl,eventually_ge_atTop 6] with j hj hj0
  filter_upwards [hj,eventually_ge_atTop 2,cut_ge_nat 6 65536,cut_ge_nat j 1]
    with n ha hn hy hz ev m k hk hm u hu
  have hs := capacity_nonneg hn ev
  have he := (abs_le.mp (ha ev m k hk hm u hu)).1
  have hi : firstConst/2 * 2^u * capacityAt n ≤ paid n l j m k u δ := by
    have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=u) (by norm_num : (1:ℝ) ≤ 2))
      (mul_nonneg hc.le hs)
    linarith only [he,ht]
  have hh := (mul_le_mul_of_nonneg_right hi
    (by positivity : 0 ≤ (cut n (primaryLevel l):ℝ)^k)).trans (paid_cap hy hj0 hz hu m k δ)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
  unfold capacityAt at hh
  linarith only [hh]

lemma negative_matched (hd : δ < 1) {b : Signature}
    (hb : b ∈ matched n l j h k u δ) :
    loadAt n l h k (excessSet n l j u) b < 0 := by
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hb
  unfold costAt at h2
  linarith only [(abs_le.mp h2).1,mul_lt_mul_of_pos_right hd h1]

#print axioms paid_cap
#print axioms many_matched
#print axioms negative_matched

end ZwsAudit.PrimeMark
end
