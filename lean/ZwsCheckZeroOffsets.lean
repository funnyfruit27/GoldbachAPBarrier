import ZwsCheckZeroDiscrepancy

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem sum_budget (hn : 1 ≤ n) (hu : u ≤ n) (hy : 0 ≤ y) (x : ℝ) :
    ∑ i ∈ Icc 1 u, (x+y/i) ≤ u*x + y*(1+Real.log n) := by
  simp only [sum_add_distrib,div_eq_mul_inv,← mul_sum,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (inverse_sum hn hu) hy)

theorem cost_bound (hw : Window n a b) (hr : Rows n a b w x y) (hy : 0 ≤ y)
    (hu : u ≤ n) (hd : 1 ≤ d) (hdu : d*u ≤ a) :
    |∑ s ∈ Icc 1 u, Λ s * box a b (d*s) w n| ≤
      Real.log n * (u*x + (y/d)*(1+Real.log n)) := by
  have hl := Real.log_natCast_nonneg n
  have hs := sum_budget (by have := hw.large; omega : 1 ≤ n) hu
    (by positivity : 0 ≤ y/d) x
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs hl))
  rw [mul_sum]
  apply sum_le_sum
  intro s h
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  rw [abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,div_div]
  have ht : Λ s ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast h1 : (0:ℝ)<s) (Nat.cast_le.mpr (h2.trans hu)))
  have hb := hr b hw.sorted le_rfl (d*s) (Nat.mul_pos hd h1) ((Nat.mul_le_mul_left d h2).trans hdu)
  rw [Nat.cast_mul] at hb
  exact mul_le_mul ht hb (abs_nonneg _) hl

theorem gain_bound (hw : Window n a b) (hr : Rows n a b w x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : u ≤ n) (hd : 1 ≤ d) (hd' : d ≤ a) (hdu : d*u ≤ a) :
    |gain n a b d u w| ≤ Real.log n * (((u:ℝ)+2)*x + ((3+Real.log n)*y)/d) := by
  have hl : Real.log d ≤ Real.log n := Real.log_le_log (by exact_mod_cast hd : (0:ℝ) < d)
    (Nat.cast_le.mpr (hd'.trans (hw.sorted.trans hw.ab.2.2)))
  have h1 := weighted_bound hw hr hx hy hd hd'
  have h2 := cost_bound hw hr hy hu hd hdu
  have h3 : |Real.log d * box a b d w n| ≤ Real.log n * (x+y/d) := by
    rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact mul_le_mul hl (hr b hw.sorted le_rfl d hd hd') (abs_nonneg _) (Real.log_natCast_nonneg _)
  rw [gain_eq]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h3)) h2).trans
    (le_of_eq (by ring)))

def observed (n a b : ℕ) (w f : ℕ → ℝ) := ∑ p ∈ Ioc a b, w p * f (n-p)

theorem raw_identity (hw : Window n a b) (w : ℕ → ℝ) (u D : ℕ) (F : ℕ → ℝ) :
    observed n a b w (Balance.both u D F) = ∑ d ∈ Icc 1 D, F d * gain n a b d u w := by
  unfold observed gain
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have ht := mem_Ioc.mp hp
  have hm : 0 < n-p := by have := hw.large; have := hw.upper; omega
  rw [Balance.switch hm,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms gain_bound
#print axioms raw_identity

end ZwsAudit.Zero
end
