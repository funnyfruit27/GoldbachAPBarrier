import ZwsCheckBoxData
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

/-- Independent Bernoulli law on the prime divisors in P. -/
def law (w : ℕ → ℝ) (P U : Finset ℕ) :=
  ∏ p ∈ P, if p ∈ U then w p else 1 - w p

theorem event_flag (hp : p.Prime) (hu : primes U) :
    flag (modulus U) p = if p ∈ U then 1 else 0 := by
  have he : p ∣ modulus U ↔ p ∈ U := by
    refine ⟨fun h => ?_,fun h => dvd_prod_of_mem (fun i => i) h⟩
    obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff (S:=U) (fun i => i)).mp h
    have : p = q := ((Nat.dvd_prime (hu q hq)).mp hd).resolve_left hp.ne_one
    exact this.symm ▸ hq
  simp only [flag,he]

theorem split_bit (h : U ⊆ P) (w F : ℕ → ℝ) :
    (∏ p ∈ P, if p ∈ U then w p else F p) =
      (∏ p ∈ U, w p) * ∏ p ∈ P \ U, F p := by
  rw [← prod_sdiff h,mul_comm]
  congr 1
  · exact prod_congr rfl (fun _ i => ite_eq_left i)
  exact prod_congr rfl fun _ i => ite_eq_right (mem_sdiff.mp i).2

theorem expectation (hp : primes P) (hs : S ⊆ P) (w F y : ℕ → ℝ) :
    (∑ U ∈ P.powerset, law y P U * affine S w F (flag (modulus U))) =
      affine S w F y := by
  let f := fun p => y p * (if p ∈ S then w p + F p else 1)
  let g := fun p => (1-y p) * (if p ∈ S then F p else 1)
  have he : affine S w F y = ∏ p ∈ P, (f p + g p) := by
    rw [affine,← cut_prod hs]
    refine prod_congr rfl fun p _ => ?_
    unfold f g
    split <;> ring
  rw [he,prod_add]
  refine sum_congr rfl fun U hU => ?_
  have hu := mem_powerset.mp hU
  rw [← split_bit hu,law,affine,← cut_prod hs,← prod_mul_distrib]
  refine prod_congr rfl fun p h => ?_
  rw [event_flag (hp p h) (hp.mono hu)]
  by_cases h₁ : p ∈ U <;> by_cases h₂ : p ∈ S <;> simp [f,g,h₁,h₂]

#print axioms expectation

end ZwsAudit.Box
end
