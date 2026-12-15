import ZwsCheckBalanceCentre

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def ceilingLine (n : ℕ) := expected (n/2) (5*n/8) -
  ((n:ℝ)*threshold n - theta (n/2)^2)/2

def total (n u : ℕ) := primeSum n (n/2) (5*n/8) u

theorem identity (hn : 1 ≤ n) (he : Even n) (u : ℕ) :
    total n u - ceilingLine n - (n:ℝ)/2 * (threshold n - centralMass n) =
    exactPairs n (n/2) (5*n/8) + primeSum n (n/2) (5*n/8) u -
      expected (n/2) (5*n/8) := by
  unfold total ceilingLine
  linarith only [reflected_all hn he]

theorem deviation (g : Global) (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ u : ℕ, Allowed n u j →
    |total n u - ceilingLine n - (n:ℝ)/2 * (threshold n - centralMass n)| ≤ ε * tol n j := by
  filter_upwards [accurate g j he,whole_window,eventually_ge_atTop 1] with n ha hw hn
  intro hv u hu
  rw [identity hn hv]
  exact ha (hw hv) hu

theorem squeeze (g : Global) (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ u : ℕ, Allowed n u j →
    (centralMass n ≤ threshold n →
      ceilingLine n - ε * tol n j ≤ total n u ∧
        total n u ≤ expected (n/2) (5*n/8) + ε * tol n j) ∧
    (total n u < ceilingLine n - ε * tol n j → threshold n < centralMass n) ∧
    (ceilingLine n + ε * tol n j < total n u → centralMass n < threshold n) := by
  filter_upwards [deviation g j he,accurate g j he,whole_window] with n hd ha hw
  intro hv u hu
  have hh := abs_le.mp (hd hv u hu)
  have hb (hc : centralMass n ≤ threshold n) : ceilingLine n - ε * tol n j ≤ total n u := by
    linarith only [hh.1,mul_nonneg (by positivity : (0:ℝ) ≤ n/2) (sub_nonneg.mpr hc)]
  refine ⟨fun hc => ⟨hb hc,?_⟩,fun hc => lt_of_not_ge fun h => hc.not_ge (hb h),?_⟩
  · have hp : 0 ≤ exactPairs n (n/2) (5*n/8) := by
      unfold exactPairs response logWeight
      refine sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg p) ?_
      unfold theta
      split
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    unfold total
    linarith only [hp,(abs_le.mp (ha (hw hv) hu)).2]
  intro hh'
  refine lt_of_not_ge fun hx => ?_
  linarith only [hh',hh.2,mul_nonpos_of_nonneg_of_nonpos
    (by positivity : (0:ℝ) ≤ n/2) (sub_nonpos.mpr hx)]

theorem original_of_one_scale (g : Global) (j : ℕ) (he : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n →
      ∃ u : ℕ, Allowed n u j ∧ total n u < ceilingLine n - ε * tol n j) :
    Sieve.Original := by
  apply goal_of_escape
  filter_upwards [h,squeeze g j he] with n hn hs
  intro hv hg
  obtain ⟨u,h1,h2⟩ := hn hv hg
  exact (hs hv u h1).2.1 h2

theorem original_near_quarter (g : Global) (he : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, Even n →
      total n (quarter n 8) < ceilingLine n - ε * ((n:ℝ) / Real.log n ^ 4)) :
    Sieve.Original := by
  apply original_of_one_scale g 4 he
  filter_upwards [h,quarter_allowed 8 4 (by decide)] with n hn hu
  exact fun hv _ => ⟨_,hu,hn hv⟩

#print axioms identity
#print axioms deviation
#print axioms squeeze
#print axioms original_of_one_scale
#print axioms original_near_quarter

end ZwsAudit.Balance
end
