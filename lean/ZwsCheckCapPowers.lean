import ZwsCheckCapEuler

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def level (n : ℕ) (y : ℝ) := ⌊(n:ℝ)^y⌋₊

def factorsAt (n : ℕ) (t x : ℝ) :=
  ((Icc 2 (level n x)).filter Nat.Prime).filter (fun r : ℕ => (n:ℝ)^t < r ∧ n.Coprime r)

theorem in_factors :
    r ∈ factorsAt n t x ↔ r.Prime ∧ (n:ℝ)^t < r ∧ (r:ℝ) ≤ (n:ℝ)^x ∧ n.Coprime r := by
  rw [factorsAt,mem_filter,mem_filter,mem_Icc,level,Nat.le_floor_iff (by positivity)]
  exact ⟨fun h => ⟨h.1.2,h.2.1,h.1.1.2,h.2.2⟩,fun h =>
    ⟨⟨⟨h.1.two_le,h.2.2.1⟩,h.1⟩,h.2.1,h.2.2.2⟩⟩

theorem large_level (hy : 0 < y) :
    Tendsto (fun n : ℕ => level n y) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop)

theorem powers_enough (ht : 0 < t) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K ≤ (n:ℝ)^t := by
  simpa only [pow_zero,mul_one] using Hinge.slow K 0 ht

theorem modulus_room (hxy : x+2*y < 1) (Q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ}, Window n a b →
      ∀ r : ℕ, (r:ℝ) ≤ (n:ℝ)^x → r * (Q * (level n y * level n y)) ≤ a := by
  filter_upwards [powers_enough (show 0<1-(x+2*y) by linarith) (2*Q)] with n hn a b hw r hr
  have hn' : (0:ℝ) < n := by exact_mod_cast (by have := hw.large;omega : 0 < n)
  have hs : (level n y:ℝ) ≤ (n:ℝ)^y := Nat.floor_le (by positivity)
  have h1 := mul_le_mul hr (mul_le_mul_of_nonneg_left
    (mul_le_mul hs hs (by positivity) (by positivity)) (Nat.cast_nonneg Q))
      (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (n:ℝ)^(x+2*y))
  rw [← Real.rpow_add hn',sub_add_cancel,Real.rpow_one,
    Real.rpow_add hn',two_mul y,Real.rpow_add hn'] at h2
  have h3 : (n:ℝ) ≤ 2*a := by exact_mod_cast hw.lower
  have h4 : (r:ℝ) * (Q*((level n y:ℝ)*(level n y:ℝ))) ≤ a := by
    linarith only [h1,h2,h3]
  exact_mod_cast h4

theorem beyond_level (hu : primes U) (hr : modulus U < r) (hpr : r.Prime)
    (p : ℕ) (hp : p ∈ U) : p ≤ modulus U ∧ ¬ p ∣ r := by
  have h1 : p ≤ modulus U := Nat.le_of_dvd (mod_pos hu) (dvd_prod_of_mem (fun i => i) hp)
  exact ⟨h1,(hu p hp).coprime_iff_not_dvd.mp
    ((Nat.coprime_primes (hu p hp) hpr).mpr (h1.trans_lt hr).ne)⟩

theorem scale_at_large (he : 0 < ε) (ht : 0 < t) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ factorsAt n t x, scale r ≤ 1 + ε := by
  filter_upwards [powers_enough ht (1+1/ε)] with n hn r hr
  obtain ⟨hp,h1,_,_⟩ := in_factors.mp hr
  rw [scale_single hp]
  have h2 : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have h3 : 1/ε ≤ (r:ℝ)-1 := by linarith only [h1,hn]
  rw [div_le_iff₀ he] at h3
  rw [← one_div,add_le_add_iff_left,div_le_iff₀ h2]
  nlinarith only [h3]

#print axioms modulus_room
#print axioms scale_at_large

end ZwsAudit.Cap
end
