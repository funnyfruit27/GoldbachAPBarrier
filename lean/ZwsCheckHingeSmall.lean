import ZwsCheckHingeSmooth
import ZwsCheckHingeDecay
import ZwsCheckZeroSurplus
import Conjectures.Goldbach.AlpogeAquilaSmoothProfileMarkedSmallFactorTail

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def tails (n : ℕ) (t : ℝ) (k : ℕ) :=
  (Ico 2 n).filter (fun m => k ≤ m.primeFactors.card ∧ (m.minFac:ℝ) ≤ (n:ℝ)^t)

def localFactor (n : ℕ) :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

theorem factor_nonneg (n : ℕ) : 0 ≤ localFactor n := by
  refine prod_nonneg fun p hp => ?_
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

theorem factor_le (n : ℕ) : localFactor n ≤ sigma n := by
  have h := sigma_ge (n:=2) le_rfl (by norm_num)
  have he : (2:ℕ).primeFactors.filter (fun p => 2 < p) = ∅ := by
    ext p
    simp [Nat.prime_two.primeFactors]
    rintro rfl
    exact le_rfl
  rw [sigma,he,prod_empty,mul_one] at h
  exact le_mul_of_one_le_left (factor_nonneg n) h

theorem smooth_small (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (k : ℕ), 0 < t → t ≤ 1 →
      ∀ᶠ n : ℕ in atTop, Even n →
      Real.log n * (∑ m ∈ tails n t k, Λ (n-m) * |mark n (spline x y) m|) ≤
        C * Real.sqrt t * (10/11 : ℝ)^k * sigma n * n := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.AlpogeAquilaSmoothProfileMarkedSmallFactorTail
    (spline x y) (cont_spline x y) (compact hx hxy hy) (cubic_decay hx hxy hy)
  refine ⟨C,hC,fun t k ht hu => ?_⟩
  obtain ⟨N,hN,hh⟩ := h t k ht hu
  filter_upwards [eventually_ge_atTop N] with n hn he
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [mul_comm]
  apply (le_div_iff₀ hl).mp
  refine (hh n hn he).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factor_le n) (by positivity))
      (Nat.cast_nonneg n)) hl.le

#print axioms smooth_small

end ZwsAudit.Hinge
end
