import ZwsCheckBalanceFactor

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def largeFactors (m u : ℕ) := ∑ s ∈ m.divisors, if u < s then Λ s else 0
def column (m d u : ℕ) :=
  (if d ∣ m then Real.log m - Real.log d else 0) -
    ∑ s ∈ Icc 1 u, if d*s ∣ m then Λ s else 0

theorem swap_condition (hs : s ∣ m) : d ∣ m/s ↔ d*s ∣ m := by
  rw [Nat.dvd_div_iff_mul_dvd hs, mul_comm s]

theorem nested (hm : 0 < m) (hd : 0 < d) (hu : ℕ) :
    (∑ s ∈ m.divisors, (if d ∣ m/s then (1:ℝ) else 0) *
      (if hu < s then Λ s else 0)) = if d ∣ m then largeFactors (m/d) hu else 0 := by
  by_cases ha : d ∣ m
  · have hset : m.divisors.filter (fun s => d ∣ m/s) = (m/d).divisors := by
      ext s
      rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
      have hl := Nat.div_pos (Nat.le_of_dvd hm ha) hd
      constructor
      · rintro ⟨⟨hs,_⟩,hv⟩
        exact ⟨(Nat.dvd_div_iff_mul_dvd ha).mpr ((swap_condition hs).mp hv),hl.ne'⟩
      rintro ⟨hs,_⟩
      have ht := (Nat.dvd_div_iff_mul_dvd ha).mp hs
      have hv := dvd_of_mul_left_dvd ht
      exact ⟨⟨hv,hm.ne'⟩,(swap_condition hv).mpr ht⟩
    rw [ite_eq_left ha,largeFactors,← hset,sum_filter]
    exact sum_congr rfl fun s _ => by split <;> simp
  rw [ite_eq_right ha]
  refine sum_eq_zero fun s hs => ?_
  have hb : ¬d ∣ m/s := fun hx => ha (dvd_of_mul_right_dvd
    ((swap_condition (Nat.dvd_of_mem_divisors hs)).mp hx))
  rw [ite_eq_right hb,zero_mul]

theorem large_calc (hm : 0 < m) (hd : 0 < d) (u : ℕ) :
    (if d ∣ m then largeFactors (m/d) u else 0) = column m d u := by
  rw [column]
  by_cases ha : d ∣ m
  · rw [ite_eq_left ha,ite_eq_left ha,largeFactors]
    have hl := Nat.div_pos (Nat.le_of_dvd hm ha) hd
    have he : (m/d).divisors.filter (· ≤ u) = (Icc 1 u).filter fun s => d*s ∣ m := by
      ext s
      rw [mem_filter,mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_div_iff_mul_dvd ha]
      refine ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos
        ((Nat.dvd_div_iff_mul_dvd ha).mpr h.1.1) hl,h.2⟩,h.1.1⟩,?_⟩
      exact fun h => ⟨⟨h.2,hl.ne'⟩,h.1.2⟩
    have ht : Real.log (m/d:ℕ) = Real.log m - Real.log d := by
      rw [Nat.cast_div ha (by positivity : (d:ℝ) ≠ 0), Real.log_div (by positivity) (by positivity)]
    rw [← ht,← ArithmeticFunction.vonMangoldt_sum,← sum_filter (s:=Icc 1 u),← he,sum_filter]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by
      by_cases h : u < s
      · simp [h,h.not_ge]
      simp [h,le_of_not_gt h]
  · rw [ite_eq_right ha,ite_eq_right ha]
    have ht (s : ℕ) : ¬d*s ∣ m := fun h => ha (dvd_of_mul_right_dvd h)
    simp [ht]

theorem switch (hm : 0 < m) (D u : ℕ) (w : ℕ → ℝ) :
    both u D w m = ∑ d ∈ Icc 1 D, w d * column m d u := by
  have he (s : ℕ) :
      (if u < s then profile D w (m/s) * Λ s else 0) =
      ∑ d ∈ Icc 1 D, w d * ((if d ∣ m/s then (1:ℝ) else 0) *
        (if u < s then Λ s else 0)) := by
    by_cases hs : u < s
    · rw [ite_eq_left hs,profile,sum_mul]
      exact sum_congr rfl fun d _ => by by_cases hd : d ∣ m/s <;> simp [hs,hd]
    simp [hs]
  rw [both]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hv := (mem_Icc.mp hd).1
  rw [← mul_sum,nested hm hv,large_calc hm hv]

#print axioms nested
#print axioms large_calc
#print axioms switch

end ZwsAudit.Balance
end
