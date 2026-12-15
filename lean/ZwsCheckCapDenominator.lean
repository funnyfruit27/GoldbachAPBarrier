import ZwsCheckCapPresift

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem denominator (hM : 1 ≤ M) (ht : 0 ≤ t) :
    Real.log t ≤ scale M * poolSum M ⌊t⌋₊ :=
  (log_le_harmonic_floor t ht).trans ((harmonic_pool _).trans (cover_bound hM _))

theorem product_pre (hu : primes U) (hn : 0 < n) (ev : Even n)
    (hc : closeProduct U ε) (hd : n.Coprime r) (hh : survives (sieve U n) r) :
    Sieve.density (localMass n) (sieve U n) * scale (n*r*modulus (sieve U n)) ≤
      (1+ε)*sigma n * scale r := by
  have hp := hu.mono (pre_subset U n)
  have he := hp.coprime (pre_safe hu hn)
  have hf := hp.coprime hh
  rw [scale_mul (Nat.coprime_mul_iff_left.mpr ⟨he,hf⟩),scale_mul hd]
  have h := mul_le_mul_of_nonneg_right (pre_product hu hn ev hc) (scale_nn r)
  linarith only [h]

theorem scaled_cap (h : Admits n a b r Z W K) (hx : n.Coprime r)
    (hz : Z = ⌊(n:ℝ)^t⌋₊) (ht : 0 < t) (hp : r.Prime)
    (he : Sieve.density (localMass n) W * scale (n*r*modulus W) ≤
      (1+ε)*sigma n * scale r) :
    main n a b r W / height n r Z W ≤
      expected a b * sigma n * (1+ε) * scale r^2 / (t * Real.log n * r) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by have := h.hw.large;omega : 0 < n)
  have hl : 0 < Real.log n := by linarith only [h.hw.high]
  have hM : 1 ≤ n*r*modulus W :=
    Nat.mul_pos (Nat.mul_pos (by have := h.hw.large;omega) h.pr) (mod_pos h.hp)
  have hd := denominator hM (by positivity : 0 ≤ (n:ℝ)^t)
  rw [← hz,Real.log_rpow hn] at hd
  have hD : t*Real.log n ≤ scale (n*r*modulus W) * height n r Z W := hd
  have hG : 0 < height n r Z W := zero_lt_one.trans_le (pool_pos _ h.size)
  have h1 : localMass n r * r = scale r := by
    rw [scale_single hp,localMass,ite_eq_left hx,Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le,Nat.cast_one]
    have hr : (r:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
    field_simp
    ring
  have hr0 : (0:ℝ) < r := by exact_mod_cast hp.pos
  rw [div_le_div_iff₀ hG (by positivity)]
  have ha := main_nn h
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hr0.le) ha
  refine hm.trans ?_
  have hj : main n a b r W * (scale (n*r*modulus W) * height n r Z W * r) =
      (expected a b * scale r * height n r Z W) *
      (Sieve.density (localMass n) W * scale (n*r*modulus W)) := by
    rw [main,densityRow,← h1]
    ring
  rw [hj]
  refine (mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg (expected_range h.hw).1 (scale_nn _)) hG.le)).trans ?_
  exact le_of_eq (by ring)

#print axioms denominator
#print axioms scaled_cap

end ZwsAudit.Cap
end
