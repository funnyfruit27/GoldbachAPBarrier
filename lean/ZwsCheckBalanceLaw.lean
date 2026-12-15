import ZwsCheckBalanceAccurate

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem arithmetic_budget (h : Ready n u) (hw : Upper n a b) (hr : GoodRows n a b (K*apErr n))
    (hc : 16*u*u ≤ n) (hh : Allowed n u j) (hK : 0 ≤ K)
    (ht : 2 * Real.log n ^ (j+3) ≤ Real.sqrt n) :
    |exactPairs n a b + primeSum n a b u - expected a b| ≤
      (20760*K+13841) * tol n (j+1) := by
  have hl : 4 ≤ Real.log n := by linarith [hw.1.high]
  have h1 := (quantitative h hw hr (by unfold apErr; positivity) hc).trans
    (main_tolerance hh hl hK)
  have h2 := (direct_bound hw.1).trans (direct_tolerance ht hl)
  have h3 := (removal h hw.1).trans (tail_tolerance hh hl)
  rw [abs_le] at h1 h2 h3 ⊢
  unfold exactPairs
  constructor <;> linarith only [h1,h2,h3]

theorem accurate (g : Global) (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {a b u : ℕ}, Upper n a b → Allowed n u j →
    |exactPairs n a b + primeSum n a b u - expected a b| ≤ ε * tol n j := by
  obtain ⟨K,hK,h⟩ := rows g
  filter_upwards [ready_eventually,polylog_sqrt (j+3) 2,
    logNatTop.eventually (eventually_ge_atTop ((20760*K+13841)/ε))]
    with n hr ht hl
  intro a b u hw hu
  have hx : 0 < Real.log n := by linarith [hw.1.high]
  obtain ⟨hc,ha⟩ := hr u j hu
  refine (arithmetic_budget hc hw (h hw.1) ha hu hK.le ht).trans ?_
  have hh : 20760*K+13841 ≤ ε * Real.log n := by
    rw [div_le_iff₀ he] at hl
    rwa [mul_comm ε]
  have hp : 0 ≤ tol n (j+1) := by unfold tol; positivity
  refine (mul_le_mul_of_nonneg_right hh hp).trans ?_
  unfold tol
  rw [pow_succ]
  exact le_of_eq (by field_simp)

theorem near_quarter (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ}, Upper n a b →
    |exactPairs n a b + primeSum n a b (quarter n 8) - expected a b| ≤
      ε * ((n:ℝ) / Real.log n ^ 4) := by
  filter_upwards [accurate g 4 he,quarter_allowed 8 4 (by decide)] with n hn hu
  intro a b hw
  exact hn hw hu

theorem across (g : Global) (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {a b u v : ℕ}, Upper n a b → Allowed n u j → Allowed n v j →
    |primeSum n a b u - primeSum n a b v| ≤ ε * tol n j := by
  filter_upwards [accurate g j (by positivity : 0 < ε/2)] with n hn
  intro a b u v hw hu hv
  have ha := abs_le.mp (hn hw hu)
  have hb := abs_le.mp (hn hw hv)
  rw [abs_le]
  constructor <;> linarith only [ha,hb]

#print axioms arithmetic_budget
#print axioms accurate
#print axioms near_quarter
#print axioms across

end ZwsAudit.Balance
end
