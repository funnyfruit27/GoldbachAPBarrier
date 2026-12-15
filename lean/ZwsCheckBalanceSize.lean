import ZwsCheckBalanceRaw

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {S T : Finset ℕ}

theorem two_gap (hS : Packet n u D S) (hT : Packet n u D T)
    (hu : 1 ≤ u) (hs : ∀ p ∈ S, p ≤ 2*u) (ht : ∀ p ∈ T, 4*u ≤ p) :
    1/2 ≤ avgLog T - avgLog S := by
  have hb := avg_bound hS.inhabited hs (fun p hp => (mem_Icc.mp (hS.contained hp)).1)
  have ha := avg_floor hT.inhabited (by omega : 1 ≤ 4*u) ht
  have he : Real.log (4*u : ℕ) = Real.log 2 + Real.log (2*u : ℕ) := by
    rw [show (4*u:ℕ)=2*(2*u) by ring,Nat.cast_mul,Nat.cast_ofNat,
      Real.log_mul (by norm_num) (by positivity)]
  have hg := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  linarith

theorem small_bound (hn : 1 ≤ n) (h : Price n) (hl : 1 ≤ Real.log n) (hu : u ≤ n)
    (h2 : u*u ≤ n) (hT : avgLog T ≤ Real.log n) (hg : 1/2 ≤ avgLog T - avgLog S) :
    |smallCoef n u S T| ≤ 26 * Real.log n ^ 7 := by
  have hp : 0 < Real.log n := by linarith
  have ha : |avgLog T + bottom n u| ≤ 3 * Real.log n ^ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (avg_nonneg T)]
    linarith only [hT,bottom_le hn h hl hu,pow_le_pow_right₀ hl (by norm_num : 1 ≤ 4),
      pow_one (Real.log n)]
  have hx := mul_le_mul (raw_mass_le hn h hl hu) ha (abs_nonneg _) (by positivity)
  have hd : 0 < avgLog T - avgLog S := by linarith
  rw [smallCoef,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_one.le) (raw_cost_le hn h hl hu h2))) hx).trans ?_
  have hb := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 26 * Real.log n ^ 7)
  linarith only [hb,pow_le_pow_right₀ hl (by norm_num : 5 ≤ 7),one_le_pow₀ hl (n:=7)]

theorem big_bound (hn : 1 ≤ n) (h : Price n) (hl : 1 ≤ Real.log n) (hu : u ≤ n)
    (h2 : u*u ≤ n) (hT : avgLog T ≤ Real.log n) (hg : 1/2 ≤ avgLog T - avgLog S) :
    |bigCoef n u S T| ≤ 28 * Real.log n ^ 7 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (raw_mass_le hn h hl hu) (small_bound hn h hl hu h2 hT hg)).trans ?_
  linarith only [pow_le_pow_right₀ hl (by norm_num : 3 ≤ 7)]

theorem vector_bound (hS : Packet n u (8*u) S) (h : (u:ℝ) ≤ 2 * S.card * Real.log n)
    (d : ℕ) : |vector S d| ≤ 16 * Real.log n := by
  rw [vector]
  split
  next hd =>
    have ht := (mem_Icc.mp (hS.contained hd)).2
    have ha : (d.totient:ℝ) ≤ 8 * u := by exact_mod_cast (Nat.totient_le _).trans ht
    rw [abs_of_nonneg (by positivity),
      div_le_iff₀ (by exact_mod_cast card_pos.mpr hS.inhabited : (0:ℝ)<S.card)]
    linarith
  next =>
    rw [abs_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)

#print axioms two_gap
#print axioms small_bound
#print axioms big_bound
#print axioms vector_bound

end ZwsAudit.Balance
end
