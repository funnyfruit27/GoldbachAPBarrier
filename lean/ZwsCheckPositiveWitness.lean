import ZwsCheckPositiveExcess

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem prime_hit (hw : Window n a b) (hr : 1 ≤ r) (hx : 0 < link n a b u r) :
    r.Coprime n ∧ ∃ s ∈ zone n a b u r, s.Prime ∧ (n-r*s).Prime := by
  have he : ∃ s ∈ zone n a b u r, s.Prime ∧ (n-r*s).Prime := by
    by_contra! h
    refine (ne_of_gt hx) ?_
    unfold link Zero.row
    refine sum_eq_zero fun s hs => ?_
    by_cases hp : s.Prime
    · rw [theta,ite_eq_right (h s hs hp),zero_mul]
    simp [theta,hp]
  refine ⟨?_,he⟩
  obtain ⟨s,hs,-,hp⟩ := he
  obtain ⟨-,hh,ht⟩ := (in_zone hw hr).mp hs
  have hg := complement_good (sample_good hw (mem_filter.mpr ⟨ht,hp⟩)) (Nat.sub_le n (r*s))
  rw [Nat.sub_sub_self hh] at hg
  exact (Nat.coprime_mul_iff_left.mp hg).1

theorem exceptional_info (hw : Window n (n/2) (5*n/8)) (ev : Even n)
    (hr : r ∈ exceptional n) :
    small n < r ∧ r ≤ n / long n ∧ survives (pool n) r ∧ r.Coprime n ∧
      ∃ s ∈ zone n (n/2) (5*n/8) (long n) r, s.Prime ∧ (n-r*s).Prime := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  obtain ⟨h3,h4,h5⟩ := slope_info h1
  have hn : 2 ≤ n := by have := hw.large; omega
  have hp : 0 ≤ predicted n r := ideal_nn hn ev h3.le _ _ _
  exact ⟨slope_far h1,h4,h5,prime_hit hw h3.le (lt_of_le_of_lt (by positivity) h2)⟩

theorem single_bound (n a b u r : ℕ) :
    link n a b u r ≤ Real.log n ^ 2 * ((n:ℝ)/r) := by
  unfold link Zero.row
  refine le_trans (sum_le_card_nsmul _ _ (Real.log n ^ 2) ?_) ?_
  · intro s hs
    have h1 := (le_abs_self _).trans (theta_max (Nat.sub_le n (r*s)))
    have h2 := (le_abs_self _).trans (theta_max ((zone_limit hs).2.trans (Nat.div_le_self _ _)))
    rw [sq]
    exact mul_le_mul h1 h2 (theta_nn _) (Real.log_natCast_nonneg n)
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (width_le _ _ _ _ _) (sq_nonneg _)

#print axioms prime_hit
#print axioms exceptional_info
#print axioms single_bound

end ZwsAudit.Positive
end
