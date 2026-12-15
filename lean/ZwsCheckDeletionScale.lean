import ZwsCheckDeletionMask
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachUniformBinaryUpper

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Deletion
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

open LixiangAnalyticNumberTheory.SieveMethods LixiangAnalyticNumberTheory.AdditiveNumberTheory

theorem rep_eq (n : ℕ) : (deleted n).card = goldbachRepCount n := rfl

theorem sieve_le (n : ℕ) : goldbachSieveFactor n ≤ sigma n := by
  refine le_trans ?_ (corr_full n (factors n))
  rw [truncCorr, inter_self]
  unfold goldbachSieveFactor factors
  refine le_of_eq (prod_congr rfl fun p hp => ?_)
  have ht : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
  unfold corr
  have h0 : 0 < (p:ℝ)-2 := by linarith
  field_simp
  ring

theorem loss_sigma : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ((deleted n).card:ℝ) ≤ C * ((n:ℝ)/Real.log n^2) * sigma n := by
  obtain ⟨C,hC,h⟩ := goldbachRepCount_uniform_upper
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  rw [rep_eq]
  exact (hn n le_rfl).trans (mul_le_mul_of_nonneg_left (sieve_le n) (by positivity))

theorem sigma_bound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
    c * sigma n ≤ Real.log (Real.log n) := by
  obtain ⟨c,hc,h⟩ := density_uniform
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn he
  simpa [density] using hn he ∅ (empty_subset _)

theorem loss_loglog : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ((deleted n).card:ℝ) ≤ C * Real.log (Real.log n) * ((n:ℝ)/Real.log n^2) := by
  obtain ⟨C,hC,h⟩ := loss_sigma
  obtain ⟨c,hc,hc'⟩ := sigma_bound
  refine ⟨C/c,by positivity,?_⟩
  filter_upwards [h,hc'] with n hn hh
  intro he
  refine hn.trans ?_
  have ht : sigma n ≤ Real.log (Real.log n) / c :=
    (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hh he)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C*((n:ℝ)/Real.log n^2))).trans ?_
  exact le_of_eq (by ring)

theorem loss_negligible (hδ : δ < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
    ((deleted n).card:ℝ) ≤ ε * ((n:ℝ)/Real.log n^(1+δ)) := by
  obtain ⟨C,hC,h⟩ := loss_loglog
  filter_upwards [h, reserve_small C hε (sub_pos.mpr hδ),
    logNatTop.eventually (eventually_gt_atTop 0)] with n hn ht hx
  intro he
  refine (hn he).trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_)
  have hs : Real.log n^2 = Real.log n ^ (1-δ) * Real.log n ^ (1+δ) := by
    rw [← Real.rpow_add hx, show 1-δ+(1+δ)=2 by ring,Real.rpow_two]
  rw [hs]
  exact le_of_eq (by field_simp)

theorem loss_at_gain (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ((deleted n).card:ℝ) ≤ ε * Sieve.scale n :=
  loss_negligible (show Sieve.gain < 1 by norm_num [Sieve.gain]) hε

#print axioms goldbachRepCount_uniform_upper
#print axioms loss_sigma
#print axioms sigma_bound
#print axioms loss_loglog
#print axioms loss_negligible
#print axioms loss_at_gain

end ZwsAudit.Deletion
end
