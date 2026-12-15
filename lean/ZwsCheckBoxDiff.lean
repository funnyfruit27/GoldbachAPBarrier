import ZwsCheckBoxRow
import ZwsCheckCapSquare

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {lo hi : ι → ℕ}

/-- All non-principal characters together for a multiaffine sieve cell.
The principal term still depends on the prime tuple. -/
theorem difference (hc : survives P n) (hp : primes P)
    (hK : 0 < K) (h : GoodSingle K) (hn : 1 ≤ Real.log n)
    (hs : Fits n lo hi) (hq : modulus P ≤ n) (w F : ℕ → ℝ) :
    |∑ zf ∈ tuples lo hi, logs zf * (affine P w F (flag (n-val zf)) -
      affine P w F (localMass (n*val zf)))| ≤ Cap.size P w F * loss n K ι := by
  have swap : (∑ zf ∈ tuples lo hi, logs zf * (affine P w F (flag (n-val zf)) -
      affine P w F (localMass (n*val zf)))) =
        ∑ U ∈ P.powerset, weight P U w F * row n lo hi (modulus U) := by
    simp only [expand,← sum_sub_distrib,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun U hU => ?_
    have hu := hp.mono (mem_powerset.mp hU)
    rw [row,mul_sum]
    refine sum_congr rfl fun zf _ => ?_
    rw [flag_mod _ hu,mass_product _ hu]
    ring
  rw [swap,expanded_size,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U hU => ?_)
  have hu := mem_powerset.mp hU
  have hv := hp.mono hu
  have : NeZero (modulus U) := ⟨(mod_pos hv).ne'⟩
  have he := hv.coprime (r:=n) (fun p i => hc p (hu i))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (row_bound he hK h hn hs
    ((modulus_mono hp hu).trans hq)) (abs_nonneg _)

#print axioms difference

end ZwsAudit.Box
end
