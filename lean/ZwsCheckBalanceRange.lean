import ZwsCheckBalanceConstruction

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def Allowed (n u J : ℕ) : Prop :=
  Real.log n ^ (J+12) ≤ Real.sqrt u ∧
  (u:ℝ)^2 * Real.log n ^ (J+12) ≤ Real.sqrt n

theorem lower_allowed (h : Allowed n u j) (hl : 4 ≤ Real.log n) :
    4 * Real.log n ≤ u ∧ 1 ≤ u := by
  have hq : Real.log n ≤ Real.sqrt u := (pow_one _).symm.trans_le
    ((pow_le_pow_right₀ (show 1 ≤ Real.log n by linarith) (by omega : 1 ≤ j+12)).trans h.1)
  have hp := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) u)
  have hu : 4*Real.log n ≤ u := by nlinarith
  exact ⟨hu,by exact_mod_cast (by linarith : (1:ℝ) ≤ u)⟩

theorem upper_allowed (h : Allowed n u j) (hl : 16 ≤ Real.log n) :
    16*u*u ≤ n := by
  have hn : 1 ≤ Real.log n := by linarith
  have hx : 16 ≤ Real.log n ^ (j+12) := hl.trans ((pow_one _).symm.trans_le
    (pow_le_pow_right₀ hn (by omega)))
  have ht := (mul_le_mul_of_nonneg_left hx (sq_nonneg (u:ℝ))).trans h.2
  have hu : (1:ℝ) ≤ u := by exact_mod_cast (lower_allowed h (by linarith)).2
  have hh : (u:ℝ)^2 * 16 ≤ n := by
    have hv : 1 ≤ Real.sqrt n := by nlinarith only [ht,hu]
    exact ht.trans ((pow_one _).symm.trans_le ((pow_le_pow_right₀ hv (by norm_num : 1 ≤ 2)).trans
      (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)).le))
  exact_mod_cast (show 16 * (u:ℝ) * u ≤ n by linarith only [hh])

theorem ready_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ (u J : ℕ), Allowed n u J → Ready n u ∧ 16*u*u ≤ n := by
  obtain ⟨M,hM⟩ := prepared
  filter_upwards [hM, logNatTop.eventually (eventually_ge_atTop 16),
    logNatTop.eventually (eventually_ge_atTop (M:ℝ))] with n hn hl hm
  intro u J h
  obtain ⟨hx,hu⟩ := lower_allowed h (by linarith)
  have hh := upper_allowed h hl
  have hv : M ≤ u := by exact_mod_cast (by linarith : (M:ℝ) ≤ u)
  exact ⟨hn u hv hx (by nlinarith) (by nlinarith),hh⟩

theorem polylog_sqrt (j : ℕ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * Real.log n ^ j ≤ Real.sqrt n := by
  have ho := (isLittleO_log_rpow_rpow_atTop (j:ℝ)
    (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have ht := ((tendsto_const_nhds (x := K)).mul ho).eventually (gt_mem_nhds (by simp : K*0<1))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht,
    eventually_ge_atTop (1:ℕ)] with n h hn
  change K*((Real.log n)^(j:ℝ)/(n:ℝ)^(1/2:ℝ))<1 at h
  rw [Real.rpow_natCast,← Real.sqrt_eq_rpow,← mul_div_assoc,
    div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hn))] at h
  exact h.le

def quarter (n t : ℕ) := ⌊Real.sqrt (Real.sqrt n) / Real.log n ^ t⌋₊

theorem quarter_allowed (t j : ℕ) (ht : j+12 ≤ t+t) :
    ∀ᶠ n : ℕ in atTop, Allowed n (quarter n t) j := by
  filter_upwards [polylog_sqrt (2*(2*(j+12)+t)) 4,logNatTop.eventually (eventually_ge_atTop 1)]
    with n h hl
  have hx : 0 < Real.log n := by linarith
  have hb : (quarter n t:ℝ) ≤ Real.sqrt (Real.sqrt n) / Real.log n ^ t :=
    Nat.floor_le (by positivity)
  constructor
  · have he : 2 * (Real.log n ^ (j+12))^2 ≤ Real.sqrt (Real.sqrt n) / Real.log n ^ t := by
      rw [le_div_iff₀ (by positivity)]
      apply Real.le_sqrt_of_sq_le
      convert h using 1
      ring
    have hf : Real.sqrt (Real.sqrt n) / Real.log n ^ t < (quarter n t:ℝ) + 1 :=
      Nat.lt_floor_add_one _
    apply Real.le_sqrt_of_sq_le
    linarith only [he,hf,one_le_pow₀ (one_le_pow₀ hl (n:=j+12)) (n:=2)]
  have hh := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp hb) 2
  rw [Real.sq_sqrt (Real.sqrt_nonneg _),mul_pow, pow_two (Real.log n ^ t),← pow_add] at hh
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl ht) (sq_nonneg _)).trans hh

#print axioms ready_eventually
#print axioms polylog_sqrt
#print axioms quarter_allowed

end ZwsAudit.Balance
end
