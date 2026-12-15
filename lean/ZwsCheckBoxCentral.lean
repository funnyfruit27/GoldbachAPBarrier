import ZwsCheckBoxUniform

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

/-- A single power saving, uniform in all factor floors (with a floor-dependent
    onset), arbitrary ranks, arbitrary positions and arbitrary side lengths. -/
theorem central (g : Global) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → ∀ᶠ n : ℕ in atTop, Even n →
      ∀ (I : Type) [Fintype I] (lo hi : I → ℕ), Fits n lo hi →
      (∀ i, (n:ℝ)^x ≤ lo i) →
        reflected n (n/2) lo hi ≤ size lo hi * sigma n * (4+ε) + (n:ℝ)^(1-δ) := by
  obtain ⟨j,hj,hh⟩ := cap_four g he
  have h : (32:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith
  have ht : 0 < 1/4 - 2/(j:ℝ) := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have hy : 1/4 - 2/(j:ℝ) < 1/4 := sub_lt_self _ (by positivity)
  refine ⟨1/(j:ℝ),by positivity,fun x hx => ?_⟩
  filter_upwards [hh,ready (U:=∅) (by simp [primes]) ht hy,Hinge.slow 1 (3*j) hx] with
    n hu hr hl ev
  intro I inst lo hi hs hf
  rw [one_mul] at hl
  exact hu ev I lo hi hs (fun i => hl.trans (hf i)) _ (hr ev).2.2.2

#print axioms central

end ZwsAudit.Box
end
