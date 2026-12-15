import ZwsCheckSieveFundamental

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

def factors (n : ℕ) := n.primeFactors.filter (2 < ·)
def corr (p : ℕ) : ℝ := ((p:ℝ)-1)/(p-2)
def truncCorr (n : ℕ) (P : Finset ℕ) := ∏ p ∈ P ∩ factors n, corr p
def base (P : Finset ℕ) := ∏ p ∈ P, (1 - (p:ℝ)⁻¹)
def head (y : ℝ) := Nat.primesLE ⌊y⌋₊

theorem mem_head (hy : 0 ≤ y) : p ∈ head y ↔ (p:ℝ) ≤ y ∧ p.Prime := by
  rw [head, Nat.mem_primesLE, Nat.le_floor_iff hy]

theorem corr_spec (hp : p ∈ factors n) :
    p.Prime ∧ p ∣ n ∧ 2 < p ∧ 1 ≤ corr p := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  have hf := Nat.mem_primeFactors.mp h1
  have h : (2:ℝ) < p := by exact_mod_cast h2
  exact ⟨hf.1,hf.2.1,h2,(le_div_iff₀ (by linarith : (0:ℝ)<p-2)).mpr (by linarith)⟩

theorem base_nonnegative {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    0 ≤ base P := by
  refine prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ ?_)
  exact_mod_cast (hP p hp).one_lt.le

theorem twin_finite (P : Finset ℕ) : (∏' p : ℕ, twin p) ≤ ∏ p ∈ P, twin p := by
  refine le_of_tendsto (f:=fun S : Finset ℕ => ∏ p ∈ S, twin p) (x:=atTop)
    twin_converges.hasProd ?_
  filter_upwards [eventually_ge_atTop P] with S hs
  exact prod_le_prod_of_subset_of_le_one₀ hs (fun p _ => (twin_bounds p).1)
    (fun p _ _ => (twin_bounds p).2)

theorem factor_dom (hn : Even n) (hp : p.Prime) :
    (1-(p:ℝ)⁻¹) * twin p * (if p ∈ factors n then corr p else 1) ≤ 1 - localMass n p := by
  rw [mass_prime n hp]
  by_cases he : p = 2
  · subst p
    have ht : 2 ∣ n := even_iff_two_dvd.mp hn
    norm_num [twin, factors, ht]
  have h2 : 2 < p := by have := hp.two_le; omega
  have h3 : (2:ℝ) < p := by exact_mod_cast h2
  have h4 : 0 < (p:ℝ)-1 := by linarith
  have h5 : 0 < (p:ℝ)-2 := by linarith
  have h6 : 0 < (p:ℝ) := by linarith
  simp only [twin, hp, h2, and_self, ite_true]
  by_cases h : p ∈ factors n
  · rw [ite_eq_left h, ite_eq_left (corr_spec h).2.1, corr]
    apply le_of_eq
    field_simp
    ring
  rw [ite_eq_right h, mul_one]
  have h7 : (1-(p:ℝ)⁻¹) * (1-1/((p:ℝ)-1)^2) = 1-((p:ℝ)-1)⁻¹ := by
    field_simp
    ring
  rw [h7]
  split
  · exact sub_le_sub_left (by positivity) _
  · exact le_rfl

theorem density_base (hn : Even n) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    base P * (∏' p : ℕ, twin p) * truncCorr n P ≤ density (localMass n) P := by
  have hp : 0 ≤ truncCorr n P := prod_nonneg fun p h =>
    zero_le_one.trans (corr_spec (mem_inter.mp h).2).2.2.2
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (twin_finite P) (base_nonnegative hP)) hp).trans ?_
  have hI : P ∩ factors n = P.filter (· ∈ factors n) := by ext; simp
  rw [truncCorr,hI,prod_filter,base,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun p h => ?_) (fun p h => factor_dom hn (hP p h))
  have ht : 0 ≤ 1 - (p:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hP p h).one_lt.le))
  refine mul_nonneg (mul_nonneg ht (twin_bounds p).1) ?_
  split
  next hf => exact zero_le_one.trans (corr_spec hf).2.2.2
  next => exact zero_le_one

#print axioms twin_finite
#print axioms factor_dom
#print axioms density_base

end ZwsAudit.Sieve
end
