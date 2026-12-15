import ZwsCheckBoxRatio
import ZwsCheckBoxSupport

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {lo hi zf : ι → ℕ}

theorem reference (h : Room n Z W) :
    principal n Z W n ≤ Sieve.density (localMass n) W * height n 1 Z W := by
  let I := allowed n 1 Z W
  have he : Sieve.density (localMass n) W * height n 1 Z W =
      ∑ S ∈ I, ∑ T ∈ I, if S = T then Sieve.density (localMass n) W *
        (∏ p ∈ S, ((p:ℝ)-1)⁻¹) else 0 := by
    unfold height poolSum
    rw [mul_sum]
    refine sum_congr rfl fun S hs => ?_
    have hh : S ∈ I := hs
    simp [hh]
  rw [he,principal]
  exact sum_le_sum fun S hs => sum_le_sum fun T ht =>
    mass_diag h.ev h.warm (allowed_legal hs).1 (allowed_legal hs).2.2.2.1
      (allowed_legal ht).2.2.2.1

theorem domination (h : Room n Z W) (he : 0 < ε) (hf : Far ε lo)
    (hz : zf ∈ tuples lo hi) :
    principal n Z W (n*val zf) ≤
      (1+ε)^Fintype.card ι * (Sieve.density (localMass n) W * height n 1 Z W) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reference h) (by positivity))
  rw [← average h,← average h,mul_sum]
  refine sum_le_sum fun U _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ratio h.ev he hf (field_ok n) hz U) (major_pos _ _ _ _ _)

#print axioms reference
#print axioms domination

end ZwsAudit.Box
end
