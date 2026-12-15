import ZwsCheckTuneMoment

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma div_exists (hd : 0 < δ) (h : 3*δ ≤ 1) : ∃ C : ℝ, DivBound C δ := by
  obtain ⟨C,hC,hc⟩ := LixiangAnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hd
  exact ⟨C,hd,h,hC,hc⟩

lemma DivBound.trunc (hc : DivBound C δ) (hn : 1 ≤ n) (ev : Even n)
    (hx : 1 ≤ X) (hu : X ≤ n) :
    |truncSigma n X - sigma n| * (X:ℝ) ≤ C * ceiling C δ * (n:ℝ)^(4*δ:ℝ) := by
  have hp : (0:ℝ) < X := by positivity
  have ht : (0:ℝ) < n := by positivity
  have h1 := moment_tail hc hn X
  rw [← prefix_eq,Zero.binary_sigma hn ev] at h1
  have h2 := hc.count n hn
  have h3 : (X:ℝ)^(3*δ:ℝ) ≤ (n:ℝ)^(3*δ:ℝ) :=
    Real.rpow_le_rpow hp.le (Nat.cast_le.mpr hu) (by have := hc.pos; positivity)
  calc
    _ = ((X:ℝ)^(1-3*δ:ℝ) * |truncSigma n X - sigma n|) * (X:ℝ)^(3*δ:ℝ) := by
      rw [mul_right_comm,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one,mul_comm]
    _ ≤ (C * (n:ℝ)^δ * ceiling C δ) * (n:ℝ)^(3*δ:ℝ) := by
      have := hc.cpos
      have := ceiling_nn C δ
      exact mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h2 (ceiling_nn _ _))) h3
        (by positivity) (by positivity)
    _ = _ := by
      rw [show 4*δ = δ+3*δ by ring,Real.rpow_add ht]
      ring

theorem series_bound (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n X : ℕ}, 1 ≤ n → Even n → 1 ≤ X → X ≤ n →
      |truncSigma n X - sigma n| * (X:ℝ) ≤ K * (n:ℝ)^ε := by
  let δ := min (ε/4) (1/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : 3*δ ≤ 1 := by linarith only [show δ ≤ 1/4 from min_le_right _ _]
  have hd2 : 4*δ ≤ ε := by linarith only [show δ ≤ ε/4 from min_le_left _ _]
  obtain ⟨C,hC⟩ := div_exists hd hd1
  have := hC.cpos
  have := ceiling_nn C δ
  refine ⟨C * ceiling C δ + 1,by positivity,?_⟩
  intro n X hn ev hx hu
  refine (hC.trunc hn ev hx hu).trans ?_
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hd2) (by positivity) (by positivity)

#print axioms DivBound.trunc
#print axioms series_bound

end ZwsAudit.Tune
end
