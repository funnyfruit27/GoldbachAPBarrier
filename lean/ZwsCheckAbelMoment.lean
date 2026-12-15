import ZwsCheckAbelMajor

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

theorem quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n Q : ℕ}, 2 ≤ n → Even n → 4 ≤ z → z^12 ≤ n →
      log n ≤ log z ^ 2 → Q^4 ≤ n → ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n z p) →
      ∑ p ∈ U, plain Q p ^ 2 ≤ C * capacityAt n * (log n / log z) ^ 2 := by
  obtain ⟨K,hK,h⟩ := bounded_form
  refine ⟨64*K+40,by positivity,?_⟩
  intro z n Q hn ev hz hy hm hq U hg
  have hu := (Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) z).trans hy
  have hQ := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) Q).trans hq
  exact moment_from_kernel hn ev hz hy hq hg (h ⟨hz,hu,hm⟩ hQ)

lemma large_border (i : ℕ) :
    ∀ᶠ n : ℕ in atTop, log n ≤ log (Crown.border n i) ^ 2 := by
  have ht : Tendsto (fun n => Crown.border n i) atTop atTop :=
    tendsto_atTop.2 (fun u => Crown.border_eventually i u)
  filter_upwards [eventually_ge_atTop 1,Crown.border_eventually i 4,
    (logNatTop.comp ht).eventually (eventually_ge_atTop (Crown.stretch i))]
    with n hn hz hs
  have hl : 0 < log (Crown.border n i) := zero_lt_one.trans_le (unit_log hz)
  rw [sq,← div_le_iff₀ hl]
  exact (Crown.border_ratio hn hz).trans hs

#print axioms quadratic
#print axioms large_border

theorem on_common :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ,
      ∑ p ∈ Crown.common n i j, plain (standard n) p ^ 2 ≤ C * capacityAt n * Crown.stretch i ^ 2 := by
  obtain ⟨C,hC,h⟩ := quadratic
  refine ⟨C,hC,?_⟩
  intro i
  filter_upwards [eventually_ge_atTop 2,Crown.border_eventually i 4,large_border i] with n hn hy hm ev j
  have hq : standard n ^ 4 ≤ n := by rw [std_cut];exact (brackets n 2).1
  refine (h hn ev hy (Crown.border_mature hy) hm hq _ (fun _ h1 => Crown.avoids h1)).trans ?_
  have hc := capacity_nonneg hn ev
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (log_nn _) (log_nn _))
    (Crown.border_ratio (by omega) hy) 2) (by positivity)

#print axioms on_common

end ZwsAudit.Abel
end
