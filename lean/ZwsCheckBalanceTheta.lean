import ZwsCheckSieveResidual
import Conjectures.Goldbach.GrhProgressionError

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def Global : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

def psiRow (j q n : ℕ) :=
  ∑ k ∈ (range (j+1)).filter (fun k => k % q = n % q), Λ k

theorem psiRow_diff (j q n : ℕ) (hj : 1 ≤ j) :
    |psiRow j q n - thetaAP j q n| ≤ 2 * Real.sqrt j * Real.log j := by
  let A := (range (j+1)).filter (fun k => k % q = n % q)
  have he : thetaAP j q n = ∑ p ∈ A.filter Nat.Prime, Λ p := by
    rw [thetaAP,Nat.floor_natCast]
    have hs : (Icc 1 j).filter (fun p => p.Prime ∧ p ≡ n [MOD q]) = A.filter Nat.Prime := by
      apply Finset.ext
      intro p
      rw [mem_filter,mem_Icc,mem_filter]
      unfold A
      rw [mem_filter,mem_range]
      unfold Nat.ModEq
      exact ⟨fun h => ⟨⟨by omega,h.2.2⟩,h.2.1⟩,fun h =>
        ⟨⟨h.2.pos,by omega⟩,h.2,h.1.2⟩⟩
    rw [hs]
    exact sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime
      (mem_filter.mp hp).2).symm
  let B := A.filter (fun p => ¬p.Prime)
  have ht : psiRow j q n - thetaAP j q n = ∑ p ∈ B, Λ p := by
    rw [he,psiRow,← sum_filter_add_sum_filter_not A Nat.Prime (fun p => Λ p)]
    exact add_sub_cancel_left _ _
  rw [ht,abs_of_nonneg (sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (by exact_mod_cast hj : (1:ℝ) ≤ j))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  have hz : (∑ p ∈ B.erase 0, Λ p) = ∑ p ∈ B, Λ p := by
    refine sum_subset (erase_subset _ _) fun p hp hn => ?_
    have hz : p = 0 := by_contra fun h => hn (mem_erase.mpr ⟨h,hp⟩)
    simp [hz]
  rw [← hz]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro p hp
  obtain ⟨h0,hp⟩ := mem_erase.mp hp
  obtain ⟨ha,hp⟩ := mem_filter.mp hp
  have := mem_range.mp (mem_filter.mp ha).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩

def apErr (n : ℕ) := Real.sqrt n * (Real.log n)^2

theorem theta_row (h : Global) : ∃ K : ℝ, 0 < K ∧ ∀ {n j q r : ℕ}, 1 ≤ Real.log n →
    2 ≤ j → j ≤ n → 1 ≤ q → q ≤ n → r.Coprime q →
    |thetaAP j q r - (j:ℝ)/q.totient| ≤ K * apErr n := by
  obtain ⟨C,hC,hp⟩ := Conjectures.Goldbach.GrhProgressionError h
  refine ⟨2+9*C,by positivity,?_⟩
  intro n j q r hn h1 h2 h3 h4 h5
  have hx : 2 ≤ (j:ℝ) := by exact_mod_cast h1
  have hy : 1 ≤ (q:ℝ) := by exact_mod_cast h3
  have hj := Real.log_le_log (by linarith : (0:ℝ)<j) (Nat.cast_le.mpr h2)
  have hq := Real.log_le_log (by linarith : (0:ℝ)<q) (Nat.cast_le.mpr h4)
  have hs := Real.sqrt_le_sqrt (Nat.cast_le.mpr h2 : (j:ℝ) ≤ n)
  have hl : Real.log (2 * (q:ℝ) * j) ≤ 3 * Real.log n := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith only [hj,hq,Real.log_le_log (by norm_num : (0:ℝ) < 2) hx]
  have h0 := Real.log_nonneg (show 1 ≤ 2*(q:ℝ)*j by nlinarith)
  refine (abs_sub_le _ (psiRow j q r) _).trans ?_
  rw [abs_sub_comm _ (psiRow j q r)]
  refine (add_le_add (psiRow_diff j q r (by omega)) (hp q r j h3 h5 h1)).trans ?_
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    (show Real.log j ≤ Real.log n ^ 2 by nlinarith only [hj,hn])
    (Real.log_nonneg (by linarith)) (by positivity)
  have hk := mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le) (pow_le_pow_left₀ h0 hl 2)
    (by positivity) (by positivity)
  exact (add_le_add hh hk).trans (le_of_eq (by unfold apErr; ring))

#print axioms psiRow_diff
#print axioms theta_row

end ZwsAudit.Balance
end
