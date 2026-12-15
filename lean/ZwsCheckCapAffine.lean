import ZwsCheckCapBox

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def affine (P : Finset ℕ) (w F X : ℕ → ℝ) :=
  ∏ q ∈ P, (w q * X q + F q)

def size (P : Finset ℕ) (w F : ℕ → ℝ) :=
  ∏ q ∈ P, (|w q| + |F q|)

def weight (P U : Finset ℕ) (w F : ℕ → ℝ) :=
  (∏ q ∈ U, w q) * ∏ q ∈ P \ U, F q

theorem expand (P : Finset ℕ) (w F X : ℕ → ℝ) :
    affine P w F X = ∑ U ∈ P.powerset, weight P U w F * ∏ q ∈ U, X q := by
  rw [affine,prod_add]
  refine sum_congr rfl (fun U _ => ?_)
  rw [prod_mul_distrib,weight,mul_right_comm]

theorem expanded_size (P : Finset ℕ) (w F : ℕ → ℝ) :
    size P w F = ∑ U ∈ P.powerset, |weight P U w F| := by
  rw [size,prod_add]
  refine sum_congr rfl fun U _ => ?_
  rw [weight,abs_mul,Finset.abs_prod,Finset.abs_prod]

def raw (n a b r : ℕ) (G : (ℕ → ℝ) → ℝ) :=
  ∑ p ∈ samples a b, (logWeight p * flag (n-p) r) * G (flag (n-p))

def densityRow (n a b r : ℕ) := expected a b * localMass n r

theorem flag_pair (hc : r.Coprime d) (m : ℕ) :
    flag m r * flag m d = flag m (r*d) := by
  have hi : r*d ∣ m ↔ r ∣ m ∧ d ∣ m :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h : r ∣ m <;> by_cases g : d ∣ m <;> simp [flag,hi,h,g]

theorem raw_affine (hp : primes P) (hr : survives P r) (n a b : ℕ) (w F : ℕ → ℝ) :
    raw n a b r (affine P w F) =
      ∑ U ∈ P.powerset, weight P U w F * AP n (samples a b) logWeight (r*modulus U) := by
  unfold raw
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U hU => ?_
  have hu := mem_powerset.mp hU
  have hpc := hp.mono hu
  have hc := hpc.coprime (r:=r) (fun p h => hr p (hu h))
  rw [AP,sum_filter,mul_sum]
  refine sum_congr rfl (fun p _ => ?_)
  rw [flag_mod _ hpc,mul_assoc,mul_left_comm (flag _ _),flag_pair hc]
  by_cases h : r * modulus U ∣ n-p <;> simp [flag,h,mul_comm]

theorem model_affine (hp : primes P) (hr : survives P r) (n a b : ℕ) (w F : ℕ → ℝ) :
    densityRow n a b r * affine P w F (localMass n) =
      ∑ U ∈ P.powerset, weight P U w F * (expected a b * localMass n (r*modulus U)) := by
  rw [densityRow,expand,mul_sum]
  refine sum_congr rfl fun U hU => ?_
  have hu := mem_powerset.mp hU
  have hpc := hp.mono hu
  have hc := hpc.coprime (r:=r) (fun p h => hr p (hu h))
  rw [mass_product n hpc,mass_mult _ hc]
  ring

#print axioms raw_affine
#print axioms model_affine

end ZwsAudit.Cap
end
