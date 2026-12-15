import ZwsCheckHingeRough

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem mobius_zero (hr : 1 < r) : ∑ d ∈ r.divisors, mob d = 0 := by
  have hv := congrArg (fun f : ArithmeticFunction ℝ => f r)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R:=ℝ))
  simpa only [mob,ArithmeticFunction.coe_zeta_mul_apply,ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply,ite_eq_right hr.ne'] using hv

theorem mobius_log (r : ℕ) :
    ∑ d ∈ r.divisors, mob d * Real.log d = -Λ r :=
  ArithmeticFunction.sum_moebius_mul_log_eq

theorem mangoldt_simple (hs : Squarefree r) : Λ r = theta r := by
  rw [theta]
  split
  · exact ArithmeticFunction.vonMangoldt_apply_prime (by assumption)
  rename_i h
  apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
  rintro ⟨p,k,hp,hk,rfl⟩
  have hk2 : 2 ≤ k := by
    by_contra! hh
    rw [show k = 1 by omega,pow_one] at h
    exact h (Nat.prime_iff.mpr hp)
  exact Nat.squarefree_iff_prime_squarefree.mp hs p (Nat.prime_iff.mpr hp)
    (by rw [← pow_two]; exact pow_dvd_pow p hk2)

theorem low_mark (hxy : band x y) (hl : 0 < Real.log n)
    (hr : 1 < r) (hrx : coordinate n r ≤ x) :
    Real.log n * mark n (spline x y) r = spanFactor x y * Λ r := by
  have he (d : ℕ) (hd : d ∈ r.divisors) :
      Real.log n * (mob d * spline x y (coordinate n d)) =
        (Real.log n * (y-x)*(x+y))*mob d - spanFactor x y*(mob d*Real.log d) := by
    have hd1 := Nat.pos_of_mem_divisors hd
    have hd2 := Nat.le_of_dvd (by omega : 0 < r) (Nat.dvd_of_mem_divisors hd)
    have hc : coordinate n d ≤ x := le_trans
      (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hd1 : (0:ℝ)<d)
        (Nat.cast_le.mpr hd2)) hl.le) hrx
    rw [spline_linear hxy.2.1.le (hxy.2.2.trans (by norm_num)) (coordinate_nonneg hl hd1) hc,
      coordinate,spanFactor]
    field_simp
  rw [mark,mul_sum,sum_congr rfl he,sum_sub_distrib,← mul_sum,← mul_sum,mobius_zero hr,mobius_log]
  ring

theorem omit_large (hxy : band x y) (hl : 0 < Real.log n)
    (hr : 0 < r) (hs : s.Prime) (hsy : y ≤ coordinate n s) :
    mark n (spline x y) (r*s) = mark n (spline x y) r := by
  symm
  refine sum_subset ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd) s,
      (mul_pos hr hs.pos).ne'⟩
  intro d hd he
  have hsd : s ∣ d := by
    by_contra h
    have hco := (hs.coprime_iff_not_dvd.mpr h).symm
    exact he (Nat.mem_divisors.mpr ⟨hco.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors hd),hr.ne'⟩)
  have hd0 := Nat.pos_of_mem_divisors hd
  have he' : y ≤ coordinate n d := hsy.trans
    (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hs.pos : (0:ℝ)<s)
      (Nat.cast_le.mpr (Nat.le_of_dvd hd0 hsd))) hl.le)
  rw [spline_off hxy.2.1.le (hxy.2.2.trans (by norm_num)) (coordinate_nonneg hl hd0) he',mul_zero]

#print axioms omit_large
#print axioms low_mark
#print axioms mangoldt_simple

end ZwsAudit.Hinge
end
