import ZwsCheckBoxReady
import ZwsCheckBoxLoss

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

def Estimate (n j : ℕ) (t δ C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (lo hi : ι → ℕ), Fits n lo hi → Tall n j lo →
    ∀ a : ℕ, Cap.level n t ≤ a →
      reflected n a lo hi ≤ size lo hi * sigma n * C + (n:ℝ)^(1-δ)

theorem family (g : Global) (he : 0 < ε) (hj : 1 ≤ j)
    (hb : 0 < β) (hj' : 1 ≤ j * β) (ht : 0 < t)
    (ht' : t < 1/4) (hloss : 2*t+(1/2+β) < 1-δ) :
    ∀ᶠ n : ℕ in atTop, Even n → Estimate n j t δ ((1+ε)^2/t) := by
  obtain ⟨K,hK,hg⟩ := good_single g
  obtain ⟨U,hu,hc⟩ := select_primes he
  filter_upwards [ready hu ht ht',negligible U hloss,log_high K,log_high 2,
    log_high (2 / Real.log (1+ε)),eventually_ge_atTop 2] with n hr hd hm hl ha hn ev
  intro I inst lo hi hs hf a h1
  obtain ⟨hw,hq,hz,_⟩ := hr ev
  have hv : 0 < Real.log n := by linarith
  refine (throughput hu hc (by omega : 0 < n) ht hz hw hq h1
    (by positivity) (long_far hf hj hl) hK hg hs).trans (add_le_add ?_ ?_)
  · have hx := mul_nonneg (size_nn lo hi) (zero_le_one.trans (sigma_ge hn ev))
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ ht.le) hx
    rw [pow_two (1+ε)]
    exact mul_le_mul_of_nonneg_right (penalty hs he hw.large ha) (by positivity)
  exact (cost hK.le hm U hs hf hw.large (by omega) hb hj' t).trans hd

theorem Estimate.weaken (h : Estimate n j t δ x) (hn : 2 ≤ n) (ev : Even n) (hc : x ≤ y) :
    Estimate n j t δ y := by
  intro I inst lo hi hs hf a h1
  exact (h _ lo hi hs hf a h1).trans (add_le_add_left (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (size_nn lo hi) (zero_le_one.trans (sigma_ge hn ev)))) _)

#print axioms family

end ZwsAudit.Box
end
