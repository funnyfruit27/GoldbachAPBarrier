import ZwsCheckBalanceGate
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinarySeries

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def coeff (q : ℕ) : ℝ := mob q ^ 2 / (q.totient:ℝ)

@[simp] theorem mob0 : mob 0 = 0 := by simp [mob]
@[simp] theorem mob1 : mob 1 = 1 := by simp [mob]
theorem mobp (hp : p.Prime) : mob p = -1 := by simp [mob,ArithmeticFunction.moebius_apply_prime hp]
theorem mobpow (hp : p.Prime) (hk : 2 ≤ k) : mob (p^k) = 0 := by
  simp [mob,ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k ≠ 0),show k ≠ 1 by omega]
theorem mob_mul (h : a.Coprime b) : mob (a*b) = mob a * mob b := by
  simp only [mob,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,Int.cast_mul]
theorem mob_le (q : ℕ) : |mob q| ≤ 1 := by
  unfold mob
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
theorem coeff_nonneg (q : ℕ) : 0 ≤ coeff q := by unfold coeff; positivity
theorem coeff_small (q : ℕ) : coeff q ≤ (q.totient:ℝ)⁻¹ := by
  rw [coeff,← one_div]
  exact div_le_div_of_nonneg_right (by nlinarith [abs_le.mp (mob_le q)]) (by positivity)
theorem coeff_le (q : ℕ) : coeff q ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with h|h
  · simp [h,coeff]
  have h1 : (1:ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr h)
  exact (coeff_small _).trans (inv_le_one_of_one_le₀ h1)

@[simp] theorem coeff0 : coeff 0 = 0 := by simp [coeff]
@[simp] theorem coeff1 : coeff 1 = 1 := by simp [coeff]
theorem coeffp (hp : p.Prime) : coeff p = 1 / ((p:ℝ)-1) := by
  simp [coeff,mobp hp,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le]
theorem coeffpow (hp : p.Prime) (hk : 2 ≤ k) : coeff (p^k) = 0 := by
  simp [coeff,mobpow hp hk]
theorem coeff_mul (h : a.Coprime b) : coeff (a*b) = coeff a * coeff b := by
  simp only [coeff,Nat.totient_mul h,Nat.cast_mul,mob_mul h,mul_pow,div_mul_div_comm]

theorem over_divisors {f : ℕ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hm : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b) (h : a.Coprime b) :
    ∑ d ∈ (a*b).divisors, f d = (∑ d ∈ a.divisors, f d) * ∑ d ∈ b.divisors, f d := by
  let F : ArithmeticFunction ℝ := ⟨f,h0⟩
  have hF : F.IsMultiplicative := ⟨h1,fun hc => hm hc⟩
  have hz := ((ArithmeticFunction.isMultiplicative_zeta.natCast (R:=ℝ)).mul hF).map_mul_of_coprime h
  simp only [ArithmeticFunction.coe_zeta_mul_apply] at hz
  exact hz

theorem prime_total (hp : p.Prime) (hk : 0 < k) :
    ∑ d ∈ (p^k).divisors, coeff d = 1 + 1/((p:ℝ)-1) := by
  rw [Nat.divisors_prime_pow hp,sum_map]
  change (∑ j ∈ range (k+1), coeff (p^j)) = _
  suffices (∑ j ∈ range (k+1), coeff (p^j)) = ∑ j ∈ range 2, coeff (p^j) by
    rw [this]
    simp [sum_range_succ,coeffp hp]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro j _ hj
  exact coeffpow hp (not_lt.mp (fun z => hj (mem_range.mpr z)))

theorem total_coeff (n : ℕ) : ∑ d ∈ n.divisors, coeff d = (n:ℝ)/n.totient := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    rw [prime_total hp hk,Nat.totient_prime_pow hp hk,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,
      Nat.cast_one,Nat.cast_pow,Nat.cast_pow]
    have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have ht : (p:ℝ)^k = (p:ℝ)^(k-1)*p := by rw [← pow_succ,Nat.sub_add_cancel hk]
    rw [ht]
    field_simp
    ring
  | coprime a b _ _ h ha hb =>
    rw [over_divisors coeff0 coeff1 coeff_mul h,ha,hb,Nat.totient_mul h,Nat.cast_mul,
      Nat.cast_mul,div_mul_div_comm]

#print axioms over_divisors
#print axioms total_coeff

end ZwsAudit.Zero
end
