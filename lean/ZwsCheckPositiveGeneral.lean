import ZwsCheckZeroSurplus

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def difference (n a b u r : ℕ) := link n a b u r - ideal n a b u r
def sumForm (n a b u : ℕ) (A : ℕ → ℝ) :=
  ∑ r ∈ Icc 1 (n/u), A r * difference n a b u r

theorem generic_profile (hz : Restrict n y) (hr : 1 ≤ r) (hh : r ≤ n/u)
    (hF : ∀ d, |F d| ≤ 1) (D : ℕ) :
    |profile D F r| ≤ y := by
  let S := (Icc 1 D).filter fun d => d ∣ r
  have hs : S ⊆ r.divisors := fun d h =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,by omega⟩
  rw [profile,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d _ => hF d)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card hs)).trans
    (hz.count r hr ((hh.trans (Nat.div_le_self n u)).trans hz.in_range))

theorem theta_max (hp : p ≤ n) : |theta p| ≤ Real.log n := by
  by_cases h : p.Prime
  · rw [theta,ite_eq_left h,abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_log (by exact_mod_cast h.pos) (Nat.cast_le.mpr hp)
  rw [theta,ite_eq_right h,abs_zero]
  exact Real.log_natCast_nonneg _

theorem remove_powers (hr : 1 ≤ r) (hh : r ≤ n/u) (hu : 1 ≤ u) (a b : ℕ) :
    |link n a b u r - Zero.row n a b u r theta Λ| ≤
      2 * Real.sqrt (n/r:ℕ) * Real.log n ^ 2 := by
  have hm : u ≤ n/r := (Nat.le_div_iff_mul_le hr).mpr (by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hu).mp hh)
  have hx : zone n a b u r ⊆ Icc 1 (n/r) := by
    intro s hs
    have h := zone_limit hs
    exact mem_Icc.mpr ⟨by omega,h.2⟩
  have hn : 1 ≤ n/r := hu.trans hm
  have hg := Real.log_natCast_nonneg n
  have hl := Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<(↑(n/r:ℕ):ℝ))
    (Nat.cast_le.mpr (Nat.div_le_self n r))
  have hs : ∑ s ∈ zone n a b u r, excess s ≤ 2 * Real.sqrt (n/r:ℕ) * Real.log n :=
    ((sum_le_sum_of_subset_of_nonneg hx fun _ _ _ => excess_pos _).trans
      (excess_sum hn)).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [abs_sub_comm,link,Zero.row,Zero.row,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hs hg).trans (le_of_eq (by ring))))
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sub,← excess,abs_mul,abs_of_nonneg (excess_pos _)]
  exact mul_le_mul_of_nonneg_right (theta_max (Nat.sub_le _ _)) (excess_pos _)

theorem diff_of_rows (n a b u r Q : ℕ) :
    difference n a b u r - Zero.row n a b u r (Zero.diff n Q) Λ =
    link n a b u r - Zero.row n a b u r theta Λ +
    (Zero.row n a b u r (Zero.model n Q) Λ - ideal n a b u r) := by
  simp only [difference,Zero.row,Zero.diff,sub_mul,sum_sub_distrib]
  ring

#print axioms generic_profile
#print axioms remove_powers
#print axioms diff_of_rows

end ZwsAudit.Positive
end
