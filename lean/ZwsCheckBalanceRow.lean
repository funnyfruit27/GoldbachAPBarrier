import ZwsCheckBalanceTheta

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def GoodRows (n a b : ℕ) (E : ℝ) : Prop :=
  ∀ j : ℕ, a ≤ j → j ≤ b → ∀ q : ℕ, 1 ≤ q → q ≤ a →
    |AP n (samples a j) logWeight q - expected a j * localMass n q| ≤ E

theorem noncoprime (hw : Window n a b) (hx : q ≤ a) (hc : ¬n.Coprime q) (hq : 1 ≤ q) :
    AP n (samples a b) w q = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hu,hv⟩ := mem_filter.mp hp
  obtain ⟨ht,hpr⟩ := mem_filter.mp hu
  have had := mem_Ioc.mp ht
  have he := (Nat.modEq_iff_dvd' (had.2.trans hw.ab.2.2)).mpr hv
  have hqp : q < p := hx.trans_lt had.1
  have he' := hpr.coprime_iff_not_dvd.mpr (fun hd => hqp.not_ge (Nat.le_of_dvd hq hd))
  exact (hc (show n.gcd q = 1 by rw [← he.gcd_eq]; exact he')).elim

theorem rows (h : Global) : ∃ K : ℝ, 0 < K ∧ ∀ {n a b : ℕ}, Window n a b →
    GoodRows n a b (K*apErr n) := by
  obtain ⟨K,hK,hr⟩ := theta_row h
  refine ⟨2*K,by positivity,?_⟩
  intro n a b hw j hl hu q hq hx
  have hw' : Window n a j := ⟨hw.large,hw.high,hw.lower,hl,hu.trans hw.upper⟩
  by_cases hc : n.Coprime q
  · have hlog : 1 ≤ Real.log n := by linarith [hw.high]
    have ha := hw.sorted.trans hw.ab.2.2
    have hj := hr hlog (hw.ab.1.trans hl) (hu.trans hw.ab.2.2) hq (hx.trans ha) hc
    have hi := hr hlog hw.ab.1 ha hq (hx.trans ha) hc
    rw [interval_ap hw',localMass,ite_eq_left hc,expected,← div_eq_mul_inv,sub_div,
      sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hj hi).trans (le_of_eq (by ring)))
  rw [noncoprime hw' hx hc hq,localMass,ite_eq_right hc,mul_zero,sub_zero,abs_zero]
  unfold apErr
  positivity

def logGap (n p : ℕ) := Real.log (n-p : ℕ)

theorem gap_anti (hw : Window n a b) (h : i ≤ j) (hj : j ≤ b) :
    logGap n j ≤ logGap n i := by
  have := hw.upper
  have := hw.large
  exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n-j))
    (Nat.cast_le.mpr (by omega))

theorem gap_range (hw : Window n a b) {i : ℕ} (hi : i ≤ b) :
    0 ≤ logGap n i ∧ logGap n i ≤ Real.log n := by
  have := hw.upper
  have := hw.large
  have hx : (1:ℝ) ≤ (n-i:ℕ) := by exact_mod_cast (by omega : 1 ≤ n-i)
  exact ⟨Real.log_nonneg hx,Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.sub_le _ _))⟩

#print axioms rows
#print axioms gap_anti
#print axioms gap_range

end ZwsAudit.Balance
end
