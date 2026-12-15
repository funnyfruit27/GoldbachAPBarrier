import ZwsCheckBoxUpper
import ZwsCheckCapPowers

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

theorem free_one (W : Finset ℕ) (hp : primes W) : survives W 1 :=
  fun _ i h => (hp _ i).ne_one (Nat.eq_one_of_dvd_one h)

theorem density_level (hu : primes U) (hc : closeProduct U ε) (hn : 0 < n) (ev : Even n)
    (ht : 0 < t) :
    Sieve.density (localMass n) (sieve U n) * (t*Real.log n) ≤
      (1+ε)*sigma n * height n 1 (Cap.level n t) (sieve U n) := by
  let W := sieve U n
  have hp := hu.mono (pre_subset U n)
  have hd := product_pre hu hn ev hc (r:=1) (Nat.coprime_one_right _) (free_one W hp)
  rw [show Cap.scale 1 = 1 by simp [Cap.scale],mul_one ((1+ε)*sigma n)] at hd
  have hM : 1 ≤ n*1*modulus W := Nat.mul_pos (Nat.mul_pos hn Nat.one_pos) (mod_pos hp)
  have hh := denominator hM (by positivity : 0 ≤ (n:ℝ)^t)
  rw [Real.log_rpow (by exact_mod_cast hn : (0:ℝ)<n)] at hh
  have hx : 1 ≤ Cap.level n t := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ)) ht.le)
  refine (mul_le_mul_of_nonneg_left hh (density_nonneg ev hp)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (zero_le_one.trans (pool_pos _ hx))

theorem throughput (hu : primes U) (hc : closeProduct U ε) (hn : 0 < n)
    (ht : 0 < t) (hz : 1 ≤ Cap.level n t)
    (h : Room n (Cap.level n t) (sieve U n)) (hu' : ∀ q ∈ sieve U n, q ≤ Cap.level n t)
    (ha : Cap.level n t ≤ a) (hx : 0 < x) (hf : Far x lo)
    (hK : 0 < K) (g : GoodSingle K) (hs : Fits n lo hi) :
    reflected n a lo hi ≤ size lo hi * sigma n * ((1+x)^Fintype.card ι * (1+ε) / t)
      + Cap.errors n (Cap.level n t) (sieve U n) (loss n K ι) * Real.log n := by
  have hl := Real.log_natCast_nonneg n
  have hd := density_level hu hc hn h.ev ht
  have hp : 0 < height n 1 (Cap.level n t) (sieve U n) :=
    zero_lt_one.trans_le (pool_pos _ hz)
  have hb := (reflected_le n a lo hi).trans
    (mul_le_mul_of_nonneg_right (box_sieve h hu' ha hz hx hf hK g hs) hl)
  rw [add_mul] at hb
  refine hb.trans (add_le_add_left ?_ _)
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ hp ht]
  have := size_nn lo hi
  have h' := mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ size lo hi * (1+x)^Fintype.card ι)
  linarith only [h']

#print axioms throughput

end ZwsAudit.Box
end
