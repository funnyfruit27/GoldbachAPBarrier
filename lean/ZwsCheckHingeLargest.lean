import ZwsCheckHingeLinear

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def topFactor (m : ℕ) :=
  if h : m.primeFactors.Nonempty then m.primeFactors.max' h else 1

def rest (m : ℕ) := m / topFactor m

theorem top_mem (hm : 1 < m) : topFactor m ∈ m.primeFactors := by
  rw [topFactor,dite_eq_left (Nat.nonempty_primeFactors.mpr hm)]
  exact max'_mem _ _

theorem le_top (hp : p ∈ m.primeFactors) : p ≤ topFactor m := by
  rw [topFactor,dite_eq_left (show m.primeFactors.Nonempty from ⟨p,hp⟩)]
  exact le_max' _ _ hp

theorem top_prime (hm : 1 < m) : (topFactor m).Prime :=
  Nat.prime_of_mem_primeFactors (top_mem hm)

theorem rest_mul (hm : 1 < m) : rest m * topFactor m = m :=
  Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (top_mem hm))

theorem rest_large (hm : 1 < m) (hp : ¬m.Prime) : 1 < rest m := by
  have h1 := rest_mul hm
  have h2 := top_prime hm
  by_contra! h
  interval_cases rest m
  · rw [zero_mul] at h1
    omega
  · rw [one_mul] at h1
    exact hp (h1 ▸ h2)

theorem rest_simple (hm : 1 < m) (h : Squarefree m) : Squarefree (rest m) :=
  fun _ hd => h _ (dvd_trans hd ⟨topFactor m,(rest_mul hm).symm⟩)

theorem split_coordinate (n : ℕ) (hm : 1 < m) (hp : ¬m.Prime) :
    coordinate n (rest m) + coordinate n (topFactor m) = coordinate n m := by
  have hr : 0 < (rest m:ℝ) := by exact_mod_cast (show 0 < rest m by have := rest_large hm hp;omega)
  have hs : 0 < (topFactor m:ℝ) := by exact_mod_cast (top_prime hm).pos
  rw [coordinate,coordinate,coordinate,← add_div,← Real.log_mul hr.ne' hs.ne',
    ← Nat.cast_mul,rest_mul hm]

theorem outside_exact (hxy : band x y) (hl : 0 < Real.log n)
    (hm : 1 < m) (hp : ¬m.Prime) (hs : Squarefree m) (hmn : m ≤ n)
    (h : 1-x ≤ coordinate n (topFactor m)) :
    Real.log n * mark n (spline x y) m = spanFactor x y * theta (rest m) := by
  have h1 := split_coordinate n hm hp
  have hmn' : coordinate n m ≤ 1 := by
    rw [coordinate,div_le_iff₀ hl,one_mul]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (Nat.cast_le.mpr hmn)
  have h2 : y ≤ coordinate n (topFactor m) := by linarith only [hxy.2.1,hxy.2.2,h]
  have h3 : coordinate n (rest m) ≤ x := by linarith only [h1,h,hmn']
  have h4 : 0 < rest m := by have := rest_large hm hp; omega
  have he := omit_large hxy hl h4 (top_prime hm) h2
  rw [rest_mul hm] at he
  rw [he,low_mark hxy hl (rest_large hm hp) h3,mangoldt_simple (rest_simple hm hs)]

#print axioms outside_exact

end ZwsAudit.Hinge
end
