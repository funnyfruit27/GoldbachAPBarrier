import ZwsCheckArcLocal

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

variable {S : Finset ℕ}

theorem multiples (h : 1 ≤ n) (S : Finset ℕ) (p : ℕ) :
    (∑ q ∈ S.filter (fun q => p ∈ q.primeFactors), ram n q) ≤
    ram n p * massSum n := by
  let T := S.filter (fun q => p ∈ q.primeFactors)
  have d (i : ℕ) (hi : i ∈ T) : p ∣ i :=
    (Nat.mem_primeFactors.mp (mem_filter.mp hi).2).2.1
  have y : Set.InjOn (fun q => q/p) (↑T : Set ℕ) := by
    intro i hi j hj e
    change i/p=j/p at e
    exact (Nat.mul_div_cancel' (d i hi)).symm.trans
      ((congrArg (p * ·) e).trans (Nat.mul_div_cancel' (d j hj)))
  have w : ∑ q ∈ T, ram n (q/p) ≤ massSum n := by
    have r := (ram_sum h).sum_le_tsum (T.image (fun q => q/p)) (fun i _ => ram_nonneg n i)
    rw [sum_image y] at r
    exact r
  calc
    _ ≤ ∑ q ∈ T, ram n p * ram n (q/p) :=
      sum_le_sum (fun q hq => ram_dvd_le n (d q hq))
    _ ≤ _ := by rw [← mul_sum];exact mul_le_mul_of_nonneg_left w (ram_nonneg ..)

theorem expansion (n : ℕ) (S : Finset ℕ) :
    ∑ q ∈ S, Real.log q * ram n q =
    ∑ p ∈ S.biUnion Nat.primeFactors,
      Real.log p * ∑ q ∈ S.filter (fun q => p ∈ q.primeFactors), ram n q := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=S.biUnion Nat.primeFactors)]
  refine sum_congr rfl fun q hq => ?_
  have take : q.primeFactors ⊆ S.biUnion Nat.primeFactors :=
    fun _ h => mem_biUnion.mpr ⟨q,hq,h⟩
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [show (S.biUnion Nat.primeFactors).filter (fun p => p ∈ q.primeFactors) =
      q.primeFactors from by ext i;rw [mem_filter];exact and_iff_right_of_imp (fun h => take h)]
  rw [← sum_mul,log_factors]
  by_cases h : Squarefree q
  · rw [Nat.prod_primeFactors_of_squarefree h]
  · rw [ram_square h,mul_zero,mul_zero]

theorem log_sum (h : 1≤n) (v : 1≤Real.log n) (S : Finset ℕ) :
    ∑ q ∈ S, Real.log q * ram n q ≤ localCost n * massSum n := by
  have s (i : ℕ) (hi : i ∈ S.biUnion Nat.primeFactors) : Nat.Prime i := by
    obtain ⟨j,_,w⟩ := mem_biUnion.mp hi
    exact Nat.prime_of_mem_primeFactors w
  rw [expansion]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prime_cost h v _ s) (tsum_nonneg (ram_nonneg n)))
  rw [sum_mul]
  exact sum_le_sum fun p _ =>
    (mul_le_mul_of_nonneg_left (multiples h S p) (Real.log_natCast_nonneg p)).trans_eq
      (mul_assoc _ _ _).symm

def cost (n q : ℕ) := (1+Real.log q) * ram n q
def ceilingCost (n : ℕ) := (1+localCost n) * (4*singularSeries n)

theorem cost_pos (n q : ℕ) : 0 ≤ cost n q :=
  mul_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg q)) (ram_nonneg ..)

theorem finite_moment (h : 1≤n) (e : Even n) (v : 1≤Real.log n) (S : Finset ℕ) :
    ∑ q ∈ S, cost n q ≤ ceilingCost n := by
  have t : 0 ≤ localCost n := by
    have := Real.log_nonneg v
    have := base_nonneg
    unfold localCost
    positivity
  have w : ∑ q ∈ S, ram n q ≤ massSum n :=
    (ram_sum h).sum_le_tsum _ (fun i _ => ram_nonneg ..)
  simp only [cost,add_mul,one_mul,sum_add_distrib]
  refine (add_le_add w (log_sum h v S)).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_left (absolute_mass h e) (by positivity)

theorem moment (h : 1≤n) (e : Even n) (v : 1≤Real.log n) :
    Summable (cost n) ∧ ∑' q : ℕ, cost n q ≤ ceilingCost n := by
  have a := summable_of_sum_le (f:=cost n) (fun i => cost_pos n i) (finite_moment h e v)
  exact ⟨a,le_of_tendsto a.hasSum (Eventually.of_forall (finite_moment h e v))⟩

#print axioms expansion
#print axioms moment

end ZwsAudit.Arc
end
