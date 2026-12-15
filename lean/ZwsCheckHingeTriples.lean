import ZwsCheckHingeSplit

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem top_range (hw : Window n a b) (hxy : band x y)
    (hp : p ∈ triples n a b t x) :
    p ∈ samples a b ∧ (rest (n-p)).Prime ∧ (topFactor (n-p)).Prime ∧
    p + rest (n-p) * topFactor (n-p) = n ∧
    (n:ℝ)^t < rest (n-p) ∧ (rest (n-p):ℝ) ≤ (n:ℝ)^x ∧
    (n:ℝ)^(1-x) ≤ topFactor (n-p) ∧ n.Coprime (rest (n-p)) := by
  obtain ⟨ha,hpr⟩ := mem_filter.mp hp
  obtain ⟨hb,hx⟩ := mem_filter.mp ha
  obtain ⟨hs,hmin,_,hnp⟩ := rough_mem.mp hb
  obtain ⟨hm,hb',_,hpn⟩ := inside hw hs
  have hl : 0 < Real.log n := by linarith only [hw.high]
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by have := hw.large;omega : 0 < n)
  have eq := rest_mul hm
  have hd : rest (n-p) ∣ n-p := ⟨_,eq.symm⟩
  have h1 := Nat.minFac_le_of_dvd hpr.two_le hd
  have h2 := split_coordinate n hm hnp
  have h3 : coordinate n (n-p) ≤ 1 := by
    rw [coordinate,div_le_iff₀ hl,one_mul]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n-p)) (Nat.cast_le.mpr hb'.le)
  have h4 : coordinate n (rest (n-p)) ≤ x := by linarith only [h2,hx,h3]
  have h5 : (rest (n-p):ℝ) ≤ (n:ℝ)^x := by
    have h6 := (div_le_iff₀ hl).mp h4
    rw [← Real.log_rpow hn] at h6
    exact (Real.log_le_log_iff (by exact_mod_cast hpr.pos) (by positivity)).mp h6
  have hc : (rest (n-p):ℝ) ≤ a := h5.trans
    (root_range hw (by linarith only [hxy.2.1,hxy.2.2]))
  refine ⟨hs,hpr,top_prime hm,by rw [eq,Nat.add_sub_of_le hpn],
    lt_of_lt_of_le hmin (Nat.cast_le.mpr h1),h5,?_,?_⟩
  · have h6 := (le_div_iff₀ hl).mp hx
    rw [← Real.log_rpow hn] at h6
    exact (Real.log_le_log_iff (by positivity) (by exact_mod_cast (top_prime hm).pos)).mp h6
  · refine (hpr.coprime_iff_not_dvd.mpr (fun hn' => ?_)).symm
    have hd' : rest (n-p) ∣ p := by
      simpa only [Nat.sub_sub_self hpn] using Nat.dvd_sub hn' hd
    have hpp := (mem_filter.mp hs).2
    have hne : rest (n-p) ≠ p := by
      exact ((Nat.cast_le.mp hc).trans_lt (mem_Ioc.mp (mem_filter.mp hs).1).1).ne
    exact hpr.coprime_iff_not_dvd.mp ((Nat.coprime_primes hpr hpp).mpr hne) hd'

theorem balanced_range (hp : p ∈ balanced n a b t x) (hw : Window n a b) (ht : 0 < t) :
    p ∈ samples a b ∧ Squarefree (n-p) ∧ ¬(n-p).Prime ∧
    ArithmeticFunction.cardFactors (n-p) ≤ ⌊1/t⌋₊ ∧
    ∀ q ∈ (n-p).primeFactors, (n:ℝ)^t < q ∧ (q:ℝ) < (n:ℝ)^(1-x) := by
  obtain ⟨ha,hx⟩ := mem_filter.mp hp
  obtain ⟨hu,hr,hs,hc⟩ := rough_mem.mp ha
  have hm := gap_pos hw hu
  have hn : 1 < n := by have := hw.large;omega
  have hl : 0 < Real.log n := by linarith only [hw.high]
  refine ⟨hu,hs,hc,clean_bound hm (Nat.sub_le _ _) hn ht hr,fun q hq => ?_⟩
  have hq' := Nat.prime_of_mem_primeFactors hq
  refine ⟨lt_of_lt_of_le hr (Nat.cast_le.mpr
    (Nat.minFac_le_of_dvd hq'.two_le (Nat.dvd_of_mem_primeFactors hq))),?_⟩
  have hh := (div_lt_iff₀ hl).mp (lt_of_not_ge hx)
  rw [← Real.log_rpow (by exact_mod_cast (by omega : 0 < n) : 0 < (n:ℝ))] at hh
  have hu' := Real.log_le_log (by exact_mod_cast hq'.pos : 0 < (q:ℝ)) (Nat.cast_le.mpr (le_top hq))
  exact (Real.log_lt_log_iff (by exact_mod_cast hq'.pos) (by positivity)).mp (hu'.trans_lt hh)

#print axioms top_range
#print axioms balanced_range

end ZwsAudit.Hinge
end
