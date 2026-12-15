import ZwsCheckHingeRestrict

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def clean (n : ℕ) (t : ℝ) (m : ℕ) := (n:ℝ)^t < m.minFac

theorem clean_bound (hm : 0 < m) (hmn : m ≤ n) (hn : 1 < n) (ht : 0 < t)
    (hr : clean n t m) : ArithmeticFunction.cardFactors m ≤ ⌊1/t⌋₊ := by
  rw [ArithmeticFunction.cardFactors_apply]
  have hp := List.pow_length_le_prod m.primeFactorsList m.minFac (fun p hp => by
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList hm.ne').mp hp
    exact Nat.minFac_le_of_dvd hpr.two_le hd)
  rw [Nat.prod_primeFactorsList hm.ne'] at hp
  have hd : ((n:ℝ)^t)^m.primeFactorsList.length ≤ n := by
    refine (pow_le_pow_left₀ (by positivity) (le_of_lt hr) _).trans ?_
    exact_mod_cast hp.trans hmn
  rw [← Real.rpow_mul_natCast (by positivity)] at hd
  have hd' := hd.trans_eq (Real.rpow_one (n:ℝ)).symm
  apply Nat.le_floor
  rw [le_div_iff₀ ht,mul_comm]
  exact (Real.rpow_le_rpow_left_iff (by exact_mod_cast hn : (1:ℝ) < n)).mp hd'

theorem rank_card (hm : 0 < m) (hmn : m ≤ n) (hn : 1 < n) (ht : 0 < t)
    (hr : clean n t m) : m.primeFactors.card ≤ ⌊1/t⌋₊ := by
  refine le_trans ?_ (clean_bound hm hmn hn ht hr)
  rw [ArithmeticFunction.cardFactors_apply,Nat.primeFactors]
  exact List.toFinset_card_le _

theorem card_sf (hm : 0 < m) :
    (m.divisors.filter Squarefree).card ≤ 2^m.primeFactors.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn Nat.primeFactors ?_ ?_
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp
      (mem_filter.mp hd).1).1 hm.ne')
  intro d hd j hj he
  have hd' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  have hj' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hj).2
  rw [he] at hd'
  exact hd'.symm.trans hj'

theorem spline_le (h : x ≤ y) (hy : y ≤ 1) (ht : 0 ≤ t) :
    |spline x y t| ≤ 1 := by
  rw [spline_pos_side h hy ht,abs_le,cap2,cap2]
  have hy' : ramp y t ≤ 1 := max_le (by norm_num) (by linarith)
  have hx' : ramp x t ≤ 1 := max_le (by norm_num) (by linarith)
  have hx0 : 0 ≤ ramp x t := le_max_left _ _
  have hy0 : 0 ≤ ramp y t := le_max_left _ _
  constructor <;> nlinarith

theorem mark_le (hl : 0 < Real.log n) (hxy : x ≤ y) (hy : y ≤ 1)
    (hm : 0 < m) :
    |mark n (spline x y) m| ≤ (2:ℝ)^m.primeFactors.card := by
  have eq : mark n (spline x y) m = ∑ d ∈ m.divisors.filter Squarefree,
      mob d * spline x y (coordinate n d) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro d hd he
    have h : ¬Squarefree d := fun h => he (mem_filter.mpr ⟨hd,h⟩)
    simp [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ m.divisors.filter Squarefree, (1:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le d)).trans (spline_le hxy hy
        (coordinate_nonneg hl (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_sf hm

#print axioms clean_bound
#print axioms mark_le

end ZwsAudit.Hinge
end
