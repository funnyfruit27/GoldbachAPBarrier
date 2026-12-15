import ZwsCheckBalanceMix
import ZwsCheckBalanceBudget

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem mob_le (d : ℕ) : |mob d| ≤ 1 := by
  unfold mob
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

theorem raw_bound (hu : u ≤ n) (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) (hK : 0 ≤ K)
    (hh : ∀ d ∈ Icc 1 u, |F d| ≤ K * (d:ℝ)⁻¹) :
    |levelSum u mob F| ≤ K * (2 * Real.log n) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 u, K * (d:ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mob_le d)).trans (hh d hd)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((inverse_sum hn hu).trans (by linarith)) hK

theorem raw_mass_le (hn : 1 ≤ n) (h : Price n) (hl : 1 ≤ Real.log n) (hu : u ≤ n) :
    |rawMass n u| ≤ 2 * Real.log n ^ 3 := by
  have he (d) (hd : d ∈ Icc 1 u) :=
    price_point h (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hu)
  exact (raw_bound hu hn hl (by positivity) he).trans (le_of_eq (by ring))

theorem raw_cost_le (hn : 1 ≤ n) (h : Price n) (hl : 1 ≤ Real.log n) (hu : u ≤ n)
    (h2 : u*u ≤ n) :
    |rawCost n u| ≤ 6 * Real.log n ^ 5 := by
  have he (d) (hd : d ∈ Icc 1 u) :=
    cost_bound h hl (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hu)
      ((Nat.mul_le_mul_right u (mem_Icc.mp hd).2).trans h2)
  exact (raw_bound hu hn hl (by positivity) he).trans (le_of_eq (by ring))

theorem bottom_le (hn : 1 ≤ n) (h : Price n) (hl : 1 ≤ Real.log n) (hu : u ≤ n) :
    |bottom n u| ≤ 2 * Real.log n ^ 4 := by
  simpa [bottom] using price_sum h hl (d:=1) le_rfl hn (show 1*u ≤ n by simpa)

variable {S T : Finset ℕ}

theorem avg_nonneg (S : Finset ℕ) : 0 ≤ avgLog S :=
  div_nonneg (sum_nonneg (fun d _ => Real.log_natCast_nonneg d)) (Nat.cast_nonneg _)

theorem avg_bound (hs : S.Nonempty) (h : ∀ p ∈ S, p ≤ n) (hp : ∀ p ∈ S, 1 ≤ p) :
    avgLog S ≤ Real.log n := by
  rw [avgLog,div_le_iff₀ (by exact_mod_cast card_pos.mpr hs : (0:ℝ)<S.card),mul_comm,
    ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun p h1 => Real.log_le_log
    (by exact_mod_cast hp p h1) (Nat.cast_le.mpr (h p h1)))

theorem avg_floor (hs : S.Nonempty) (hu : 1 ≤ u) (h : ∀ p ∈ S, u ≤ p) :
    Real.log u ≤ avgLog S := by
  rw [avgLog,le_div_iff₀ (by exact_mod_cast card_pos.mpr hs : (0:ℝ)<S.card),mul_comm,
    ← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun p h1 =>
    Real.log_le_log (by exact_mod_cast hu) (Nat.cast_le.mpr (h p h1)))

#print axioms raw_bound
#print axioms raw_mass_le
#print axioms raw_cost_le
#print axioms bottom_le
#print axioms avg_bound
#print axioms avg_floor

end ZwsAudit.Balance
end
