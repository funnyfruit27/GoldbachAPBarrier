import ZwsCheckBoxCost

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

theorem span (hu : primes U) (ht : t < 1/4) :
    ∀ᶠ n : ℕ in atTop, modulus (sieve U n) * (Cap.level n t * Cap.level n t) ≤ n/2 := by
  filter_upwards [powers_enough (show 0 < 1-2*t by linarith) (2*modulus U),
    eventually_ge_atTop 1] with n hn h1
  have hp : (0:ℝ)<n := by exact_mod_cast h1
  have hz : (Cap.level n t:ℝ) ≤ (n:ℝ)^t := Nat.floor_le (by positivity)
  have hh := mul_le_mul hn (mul_le_mul hz hz (by positivity) (by positivity))
    (by positivity) (by positivity)
  rw [← Real.rpow_add hp,← Real.rpow_add hp,show 1-2*t+(t+t)=1 by ring,Real.rpow_one] at hh
  have hy : 2 * modulus U * (Cap.level n t * Cap.level n t) ≤ n := by exact_mod_cast hh
  apply Nat.le_div_iff_mul_le (by norm_num : 0 < 2) |>.mpr
  rw [mul_comm _ 2,← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (modulus_mono hu (pre_subset U n)))).trans hy

theorem log_high (K : ℝ) : ∀ᶠ n : ℕ in atTop, K ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop K

theorem ready (hu : primes U) (ht : 0 < t) (ht' : t < 1/4) :
    ∀ᶠ n : ℕ in atTop, Even n →
      Room n (Cap.level n t) (sieve U n) ∧ (∀ q ∈ sieve U n, q ≤ Cap.level n t) ∧
      1 ≤ Cap.level n t ∧ Cap.level n t ≤ n/2 := by
  filter_upwards [span hu ht',prices,log_high 1,
    (large_level ht).eventually_ge_atTop (modulus U),eventually_ge_atTop 1] with n hb hp hl hz h1 ev
  have hw := hu.mono (pre_subset U n)
  have hZ := (mod_pos hu).trans_le hz
  have hle := Nat.le_mul_of_pos_left (Cap.level n t * Cap.level n t) (mod_pos hw)
  refine ⟨⟨ev,hp,hl,hw,pre_safe hu h1,hb.trans (Nat.div_le_self _ _)⟩,?_,hZ,
    (Nat.le_mul_of_pos_left _ hZ).trans (hle.trans hb)⟩
  intro q hq
  exact (Nat.le_of_dvd (mod_pos hu)
    (dvd_prod_of_mem (fun i => i) (pre_subset U n hq))).trans hz

#print axioms ready

end ZwsAudit.Box
end
