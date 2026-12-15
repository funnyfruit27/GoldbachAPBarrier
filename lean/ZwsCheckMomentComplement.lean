import ZwsCheckMomentMark

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.vonMangoldt
open ArithmeticFunction in
lemma mu_cancel (hm : 1 < m) : (∑ d ∈ m.divisors, mob d) = 0 := by
  unfold mob
  rw [← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta]
  simp [hm.ne']

lemma mu_log (hs : Squarefree m) (hc : ¬m.Prime) :
    (∑ d ∈ m.divisors, mob d * log d) = 0 := by
  have h : ¬IsPrimePow m := fun h => hc (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,h⟩)
  unfold mob
  simpa only [ArithmeticFunction.log_apply,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h,neg_zero]
    using (ArithmeticFunction.sum_moebius_mul_log_eq (n:=m))

lemma mu_flip (hs : Squarefree m) (hd : d ∣ m) : mob d = mob m * mob (m/d) := by
  have hh : Squarefree (d * (m/d)) := by rw [Nat.mul_div_cancel' hd];exact hs
  have he := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (Nat.coprime_of_squarefree_mul hh)
  rw [Nat.mul_div_cancel' hd] at he
  have hz := ArithmeticFunction.moebius_sq_eq_one_of_squarefree
    (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  unfold mob
  rw [he,Int.cast_mul,mul_assoc,← sq,← Int.cast_pow,hz,Int.cast_one,mul_one]

lemma coord_prod (hm : 1 < m) (n d : ℕ) :
    coordinate n m * coordinate m d = coordinate n d := by
  have hh := log_pos (by exact_mod_cast hm : 1 < (m:ℝ))
  unfold coordinate
  rw [div_mul_div_comm,mul_comm (log n),mul_div_mul_left _ _ hh.ne']

lemma coord_flip (hs : Squarefree m) (hd : d ∣ m) (n : ℕ) :
    coordinate n m - coordinate n d = coordinate n (m/d) := by
  have hd' : (d:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hs.ne_zero)).ne'
  unfold coordinate
  rw [Nat.cast_div hd hd',Real.log_div (by exact_mod_cast hs.ne_zero) hd',sub_div]

lemma flipped_sum (hs : Squarefree m) (n : ℕ) (f : ℝ → ℝ) :
    (∑ d ∈ m.divisors, mob d * f (coordinate n m - coordinate n d)) = mob m * mark n f m := by
  rw [mark,← Nat.sum_div_divisors m (fun d => mob d * f (coordinate n d)),mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors hd
  rw [coord_flip hs hd' n,mu_flip hs hd',mul_assoc]

#print axioms mu_log
#print axioms mu_flip
#print axioms flipped_sum

end ZwsAudit.Moment
end
