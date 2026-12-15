import ZwsCheckZeroColumn

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

structure Restrict (n : ℕ) (y : ℝ) : Prop where
  pos : 1 ≤ n
  large : 1 ≤ y
  log : (Real.log (↑(n^2:ℕ):ℝ))^2 ≤ y
  price : Price (n^2)
  count : ∀ m : ℕ, 1 ≤ m → m ≤ n^2 → (m.divisors.card:ℝ) ≤ y

theorem Restrict.in_range (h : Restrict n y) : n ≤ n^2 := by
  rw [pow_two]; exact Nat.le_mul_of_pos_left n h.pos

theorem Restrict.card (h : Restrict n y) : (n.divisors.card:ℝ) ≤ y :=
  h.count n h.pos h.in_range

theorem local_mass_eq (hm : 1 ≤ m) (Q : ℕ) :
    combine Q (clean m) = ∑ q ∈ m.divisors.filter (· ≤ Q), coeff q := by
  have h : ((Icc 1 Q).filter fun q => q ∣ m) = m.divisors.filter (· ≤ Q) := by
    ext q
    rw [mem_filter,mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,h.2⟩,h.1.1⟩⟩
  change (∑ q ∈ Icc 1 Q, localTerm m q) = _
  simp_rw [localTerm_eq]
  rw [← sum_filter,h]

theorem local_mass_error (hz : Restrict n y) (hm : 1 ≤ m) (hb : m ≤ n^2) (hQ : 1 ≤ Q) :
    |combine Q (clean m) - (m:ℝ)/m.totient| ≤ y * (y / Q) := by
  rw [abs_sub_comm,local_mass_eq hm,← total_coeff,← sum_sdiff_eq_sub (filter_subset _ _)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hy : 0 ≤ y := zero_le_one.trans hz.large
  have hh : ∀ q ∈ m.divisors \ m.divisors.filter (· ≤ Q), |coeff q| ≤ y/Q := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    have hu : Q < q := lt_of_not_ge fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
    have hl := Nat.pos_of_mem_divisors h1
    have hs := (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors h1)).trans hb
    rw [abs_of_nonneg (coeff_nonneg _),div_eq_mul_inv]
    exact (coeff_small _).trans ((hz.price _ hl hs).trans (mul_le_mul hz.log
      (inv_anti₀ (by exact_mod_cast hQ : (0:ℝ) < Q) (Nat.cast_le.mpr hu.le))
      (by positivity) hy))
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
    (hz.count m hm hb)) (by positivity)

theorem small_density (hw : Window n a b) (e : ℕ) :
    |density n a b e| ≤ (n:ℝ)/e := by
  have h : 0 ≤ expected a b := sub_nonneg.mpr (Nat.cast_le.mpr hw.sorted)
  have h' : expected a b ≤ n :=
    (sub_le_self (b:ℝ) (Nat.cast_nonneg a)).trans (Nat.cast_le.mpr hw.ab.2.2)
  have hn : (0:ℝ) < n := by exact_mod_cast (by have := hw.large; omega : 0 < n)
  rw [density,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀
    (Nat.cast_le.mpr (Nat.totient_le n)) hn.le)).trans (div_le_div_of_nonneg_right h' (by positivity))

theorem model_accuracy (hz : Restrict n y) (hw : Window n a b)
    (he : 1 ≤ e) (hb : e ≤ n) (hQ : 1 ≤ Q) :
    |AP n (Ioc a b) (model n Q) e - expected a b * localMass n e| ≤
      2 * (Q:ℝ)^3 * y + ((n:ℝ) * (y * (y / Q))) / e := by
  have hy : 0 ≤ y := zero_le_one.trans hz.large
  by_cases hc : e.Coprime n
  · rw [← full_density hz.pos he hc]
    refine (abs_sub_le _ (density n a b e * combine Q (clean (n*e))) _).trans
      (add_le_add ((ap_core hw he hc Q).trans (mul_le_mul_of_nonneg_left hz.card (by positivity))) ?_)
    rw [← mul_sub,abs_mul]
    have hs : n*e ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_left n hb
    exact (mul_le_mul (small_density hw e)
      (local_mass_error hz (Nat.mul_pos hz.pos he) hs hQ) (abs_nonneg _) (by positivity)).trans
        (le_of_eq (by ring))
  have hbad : ¬n.Coprime e := fun h => hc h.symm
  rw [ap_model_bad hw hc,localMass,ite_eq_right hbad,mul_zero,sub_zero,abs_zero]
  positivity

#print axioms local_mass_error
#print axioms model_accuracy

end ZwsAudit.Zero
end
