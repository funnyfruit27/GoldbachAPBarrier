import ZwsCheckBalanceSize

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {S T : Finset ℕ}

theorem chosen_size (hn : 1 ≤ n) (h : Price n) (hl : 1 ≤ Real.log n)
    (hu : u ≤ n) (h2 : u*u ≤ n)
    (hS : Packet n u (8*u) S) (hT : Packet n u (8*u) T)
    (h1 : (u:ℝ) ≤ 2 * S.card * Real.log n) (h3 : (u:ℝ) ≤ 2 * T.card * Real.log n)
    (ht : avgLog T ≤ Real.log n) (hg : 1/2 ≤ avgLog T - avgLog S) (d : ℕ) :
    |chosen n u S T d| ≤ 865 * Real.log n ^ 8 := by
  have hx : 0 < Real.log n := by linarith
  have ha := mul_le_mul (small_bound hn h hl hu h2 ht hg) (vector_bound hS h1 d)
    (abs_nonneg _) (by positivity)
  have hb := mul_le_mul (big_bound hn h hl hu h2 ht hg) (vector_bound hT h3 d)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ha hb
  have he : |if d ≤ u then mob d else 0| ≤ 1 := by
    split
    · exact mob_le _
    norm_num
  unfold chosen mix
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add he ha)) hb).trans ?_)
  linarith only [one_le_pow₀ hl (n:=8)]

theorem weight_bound (h : ∀ d, |w d| ≤ K) (D : ℕ) :
    weightNorm D w ≤ (D:ℝ) * K := by
  refine (sum_le_card_nsmul _ _ K (fun d _ => h d)).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]

theorem weight_harmonic (h : ∀ d, |w d| ≤ K) (hk : 0 ≤ K)
    (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) (hd : D ≤ n) :
    ∑ d ∈ Icc 1 D, |w d| / (d:ℝ) ≤ K * (2 * Real.log n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((inverse_sum hn hd).trans (by linarith : 1+Real.log n ≤ 2*Real.log n)) hk)
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (h d) (by positivity)

#print axioms chosen_size
#print axioms weight_bound
#print axioms weight_harmonic

end ZwsAudit.Balance
end
