import ZwsCheckSieveGap

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

def modulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def localMass (n q : ℕ) : ℝ :=
  if n.Coprime q then (Nat.totient q : ℝ)⁻¹ else 0

variable {S T : Finset ℕ}

theorem mod_pos (hS : ∀ p ∈ S, Nat.Prime p) : 0 < modulus S :=
  prod_pos fun p hp => (hS p hp).pos

theorem mod_inj (hS : ∀ p ∈ S, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p)
    (eq : modulus S = modulus T) : S = T := by
  exact (Nat.primeFactors_prod hS).symm.trans
    ((congrArg Nat.primeFactors eq).trans (Nat.primeFactors_prod hT))

theorem mod_dvd (hS : ∀ p ∈ S, Nat.Prime p) :
    modulus S ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem (fun q => q) hp) h, ?_⟩
  exact prod_primes_dvd n (fun p hp => (hS p hp).prime)

theorem mass_mult (n : ℕ) (hc : p.Coprime q) :
    localMass n (p*q) = localMass n p * localMass n q := by
  unfold localMass
  simp only [Nat.coprime_mul_iff_right, Nat.totient_mul hc, Nat.cast_mul, mul_inv]
  split_ifs <;> first | rfl | tauto | simp

theorem mass_product (n : ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, localMass n p) = localMass n (modulus S) := by
  induction S using Finset.induction_on with
  | empty => simp [modulus,localMass]
  | @insert p T hp ih =>
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    have hc : p.Coprime (modulus T) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes (hS p (mem_insert_self _ _)) (hT q hq)).mpr
        (fun e => hp (e.symm ▸ hq))
    have hm : modulus (insert p T) = p * modulus T := prod_insert hp
    rw [prod_insert hp, ih hT, hm, mass_mult _ hc]

theorem mass_prime (n : ℕ) (hp : Nat.Prime p) :
    localMass n p = if p ∣ n then 0 else ((p:ℝ)-1)⁻¹ := by
  unfold localMass
  simp only [show n.Coprime p ↔ ¬p ∣ n from Nat.coprime_comm.trans hp.coprime_iff_not_dvd, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le,
    Nat.cast_one]
  by_cases h : p ∣ n <;> simp [h]

theorem mass_bounds (hn : Even n) (hp : Nat.Prime p) :
    0 ≤ localMass n p ∧ localMass n p ≤ 1/2 ∧ localMass n p ≤ 2 / p := by
  rw [mass_prime n hp]
  split
  · exact ⟨le_rfl, by norm_num, by positivity⟩
  next hf =>
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hf (even_iff_two_dvd.mp hn)
    have hg : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    have hv : 0 < (p:ℝ)-1 := by linarith
    exact ⟨by positivity, (inv_le_iff_one_le_mul₀ hv).mpr (by linarith),
      (inv_le_iff_one_le_mul₀ hv).mpr (by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ)<p)]
        linarith)⟩

theorem mass_nonneg (n q : ℕ) : 0 ≤ localMass n q := by
  unfold localMass
  split <;> positivity

#print axioms mod_inj
#print axioms mod_dvd
#print axioms mass_product
#print axioms mass_bounds

end ZwsAudit.Sieve
end
