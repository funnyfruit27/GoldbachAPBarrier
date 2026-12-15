import ZwsCheckPositiveUniform

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def slopes (n : ℕ) :=
  ((Icc 1 (n / long n)).erase 1).filter (survives (pool n))

theorem root_link (hw : Window n a b) (hb : b + u < n) :
    link n a b u 1 = exactPairs n a b := by
  rw [link,Zero.row,half_character]
  simp_rw [one_mul]
  refine sum_bij' (fun s _ => n-s) (fun p _ => n-p) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simpa only [one_mul] using ((in_zone hw le_rfl).mp hs).2.2
  · intro p hp
    have h := (mem_Ioc.mp hp).2
    rw [in_zone hw le_rfl,one_mul,Nat.sub_sub_self (by omega : p ≤ n)]
    exact ⟨by omega,Nat.sub_le _ _,hp⟩
  · intro s hs
    exact Nat.sub_sub_self ((zone_limit hs).2.trans (Nat.div_le_self _ _))
  · intro p hp
    exact Nat.sub_sub_self ((mem_Ioc.mp hp).2.trans hw.ab.2.2)
  · intro s hs
    rw [pairValue,Nat.sub_sub_self ((zone_limit hs).2.trans (Nat.div_le_self _ _))]

theorem root_pass (n : ℕ) : survives (pool n) 1 := by
  intro p hp
  exact fun hd => (pool_spec n p hp).2.ne_one (Nat.eq_one_of_dvd_one hd)

theorem split_sift (hu : 1 ≤ long n) (hn : long n ≤ n) (f : ℕ → ℝ) :
    (∑ r ∈ Icc 1 (n/long n), sieveWeight n r * f r) = f 1 + ∑ r ∈ slopes n, f r := by
  have ht : 1 ∈ Icc 1 (n/long n) :=
    mem_Icc.mpr ⟨le_rfl,(Nat.le_div_iff_mul_le hu).mpr (by simpa)⟩
  rw [← add_sum_erase _ _ ht,slopes,sum_filter,sieveWeight,survivesAt,mass_flag,
    ite_eq_left (root_pass n),one_mul]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [survivesAt,mass_flag]
  split <;> simp

theorem away_formula (hw : Window n a b) (ev : Even n) (hu : 1 ≤ long n)
    (hb : b + long n < n) :
    (∑ r ∈ slopes n, difference n a b (long n) r) =
      deltaSum n a b + expected a b * sigma n - exactPairs n a b := by
  have hn : 1 ≤ n := by omega
  unfold deltaSum sumForm
  rw [split_sift hu (by omega),difference,root_link hw hb,root_ideal hw hb,binary_sigma hn ev]
  ring

theorem away_upper (hu : 1 ≤ long n) (hn : long n ≤ n) :
    (∑ r ∈ slopes n, link n a b (long n) r) ≤ raw n a b := by
  unfold raw realSum
  rw [split_sift hu hn]
  exact le_add_of_nonneg_left (link_nn _ _ _ _ _)

#print axioms root_link
#print axioms split_sift
#print axioms away_formula
#print axioms away_upper

end ZwsAudit.Positive
end
