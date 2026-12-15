import ZwsCheckZeroProfile

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def link (n a b u r : ℕ) := row n a b u r theta theta
def centered (n a b u : ℕ) :=
  ∑ r ∈ Ioc u (n/u), profile u mob r * (link n a b u r - ideal n a b u r)
def weightedMain (n a b u : ℕ) :=
  ∑ r ∈ Icc 1 (n/u), profile u mob r * ideal n a b u r

theorem large_indices (u v : ℕ) : (Icc 1 v).filter (u < ·) = Ioc u v := by
  ext r; simp only [mem_filter,mem_Icc,mem_Ioc]; omega

theorem side_exchange (hw : Window n a b) (hu : 1 ≤ u) :
    side n a b u = ∑ r ∈ Ioc u (n/u), profile u mob r * link n a b u r := by
  let f := fun p s : ℕ => theta p *
    (if u < (n-p)/s then profile u mob ((n-p)/s) * theta s else 0)
  have he : side n a b u = ∑ p ∈ Ioc a b, ∑ s ∈ (n-p).divisors.filter (u < ·), f p s := by
    rw [side,← observed_theta,observed]
    refine sum_congr rfl fun p _ => ?_
    rw [pureTail,mul_sum,sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : u < s <;> simp [hs,f]
  rw [he,swap_pair hw hu,← large_indices,sum_filter]
  refine sum_congr rfl fun r hr => ?_
  by_cases h : u < r
  · rw [ite_eq_left h,link,row,mul_sum]
    refine sum_congr rfl fun s hs => ?_
    unfold f
    rw [(index_out hw (mem_Icc.mp hr).1 hs).2.2.2,ite_eq_left h]
    ring
  rw [ite_eq_right h]
  refine sum_eq_zero fun s hs => ?_
  unfold f
  rw [(index_out hw (mem_Icc.mp hr).1 hs).2.2.2,ite_eq_right h,mul_zero]

theorem root_ideal (hw : Window n a b) (hb : b+u<n) :
    ideal n a b u 1 = expected a b * goldbachBinarySingularSeries n := by
  rw [ideal,ite_eq_left (show Nat.Coprime 1 n by simp),root_interval hw hb,mul_one]

theorem weighted_split (hw : Window n a b) (hu : 1 ≤ u) (hb : b+u < n) :
    weightedMain n a b u = expected a b * goldbachBinarySingularSeries n +
      ∑ r ∈ Ioc u (n/u), profile u mob r * ideal n a b u r := by
  have hr : 1 ∈ Icc 1 (n/u) := mem_Icc.mpr
    ⟨le_rfl,(Nat.le_div_iff_mul_le hu).mpr (by omega)⟩
  rw [← root_ideal hw hb,← large_indices,sum_filter,weightedMain]
  have he : ideal n a b u 1 = ∑ r ∈ Icc 1 (n/u),
      if r=1 then ideal n a b u r else 0 := by rw [sum_ite_eq',ite_eq_left hr]
  rw [he,← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  by_cases h : u < r
  · simp [h,show r ≠ 1 by omega]
  rw [ite_eq_right h,add_zero,profile_small le_rfl
    (show first u mob from fun _ _ => rfl) (mem_Icc.mp hr).1 (le_of_not_gt h)]
  split <;> simp

theorem centered_eq (hw : Window n a b) (hu : 1 ≤ u) (hb : b+u < n) :
    exactPairs n a b + centered n a b u - expected a b * goldbachBinarySingularSeries n =
    exactPairs n a b + side n a b u - weightedMain n a b u := by
  rw [side_exchange hw hu,weighted_split hw hu hb,centered]
  simp only [mul_sub,sum_sub_distrib]
  ring

#print axioms side_exchange
#print axioms weighted_split
#print axioms centered_eq

end ZwsAudit.Zero
end
