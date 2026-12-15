import ZwsCheckBalancePowers

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem logLeft (hw : Window n a b) (hp : p ∈ samples a b) :
    0 ≤ logWeight p ∧ logWeight p ≤ Real.log n := by
  have ht := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hx := (mem_filter.mp hp).2.pos
  exact ⟨Real.log_natCast_nonneg p,Real.log_le_log
    (by exact_mod_cast hx) (Nat.cast_le.mpr (ht.trans hw.ab.2.2))⟩

theorem direct_bound (hw : Window n a b) :
    |response n a b Λ - response n a b theta| ≤ 2 * Real.sqrt n * (Real.log n)^2 := by
  have hn := hw.large
  have hx (p) (hp : p ∈ samples a b) : 1 ≤ n-p := by
    have ht := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hu := hw.upper
    omega
  let S := (samples a b).image (fun p => n-p)
  have he : ∑ p ∈ samples a b, excess (n-p) = ∑ i ∈ S, excess i := by
    symm
    apply sum_image
    intro p hp q hq hab
    change n-p = n-q at hab
    have := hx p hp
    have := hx q hq
    omega
  have hs : S ⊆ Icc 1 n := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨hx p hp,Nat.sub_le _ _⟩
  rw [response,response,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ samples a b, Real.log n * excess (n-p) := by
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (logLeft hw hp).1,
        ← excess,abs_of_nonneg (excess_pos (n-p))]
      exact mul_le_mul_of_nonneg_right (logLeft hw hp).2 (excess_pos _)
    _ ≤ Real.log n * (2 * Real.sqrt n * Real.log n) := by
      rw [← mul_sum,he]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
        (fun s _ _ => excess_pos s)).trans (excess_sum (by omega))) (Real.log_natCast_nonneg _)
    _ = _ := by ring

#print axioms logLeft
#print axioms direct_bound

end ZwsAudit.Balance
end
