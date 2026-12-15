import ZwsCheckBoxRatio

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {lo hi : ι → ℕ}

def Tall (n j : ℕ) (lo : ι → ℕ) : Prop :=
  ∀ i, (Real.log n)^(3*j) ≤ lo i

theorem base_power (hs : Fits n lo hi) (hx : 0 ≤ x)
    (hu : ∀ i, x ≤ lo i) : x^Fintype.card ι ≤ n := by
  rw [← card_univ,← prod_const]
  have he : ∏ i, (hi i:ℝ) ≤ n := by exact_mod_cast hs.below
  exact (prod_le_prod₀ (fun _ _ => hx) (fun i _ =>
    (hu i).trans (Nat.cast_le.mpr (hs.sorted i)))).trans he

theorem coarse_rank (hs : Fits n lo hi) : (Fintype.card ι : ℝ) ≤ 2 * Real.log n := by
  have hh := Real.log_le_log (by positivity) (base_power hs (x:=2) (by norm_num)
    (fun i => by exact_mod_cast hs.start i))
  rw [Real.log_pow] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (Fintype.card ι))]

theorem all_factors (hs : Fits n lo hi) (ht : Tall n j lo)
    (hx : 1 ≤ Real.log n) (hK : 0 ≤ K) (hK' : K ≤ Real.log n)
    (hb : 0 < β) (hj : 1 ≤ (j:ℝ) * β) :
    (K * Real.log n^2)^Fintype.card ι ≤ (n:ℝ)^β := by
  have h1 := base_power hs (by positivity : 0 ≤ Real.log n^(3*j)) ht
  rw [pow_mul,← pow_mul,Nat.mul_comm j,pow_mul] at h1
  have hp : 1 ≤ (Real.log n^3)^Fintype.card ι := one_le_pow₀ (one_le_pow₀ hx)
  have h2 := Real.rpow_le_rpow_of_exponent_le hp hj
  rw [Real.rpow_one,Real.rpow_natCast_mul (by positivity)] at h2
  refine le_trans ?_ (h2.trans (Real.rpow_le_rpow (by positivity) h1 hb.le))
  refine pow_le_pow_left₀ (by positivity) ?_ _
  exact (mul_le_mul_of_nonneg_right hK' (sq_nonneg _)).trans_eq (by ring)

omit [Fintype ι] in
theorem long_far (ht : Tall n j lo) (hj : 1 ≤ j) (hx : 2 ≤ Real.log n) :
    Far (1 / (Real.log n)^2) lo := by
  intro i
  have hl : 0 < Real.log n := by linarith
  have hh := (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log n)
    (by omega : 3 ≤ 3*j)).trans (ht i)
  field_simp
  nlinarith only [hh,mul_le_mul_of_nonneg_right hx (sq_nonneg (Real.log n)),
    show 4 ≤ Real.log n ^ 2 by nlinarith]

theorem penalty (hs : Fits n lo hi) (he : 0 < ε)
    (hl : 1 ≤ Real.log n) (hl' : 2 / Real.log (1+ε) ≤ Real.log n) :
    (1 + 1/(Real.log n)^2)^Fintype.card ι ≤ 1+ε := by
  have hv : 0 < Real.log n := by linarith
  have hw := Real.log_pos (show 1 < 1+ε by linarith)
  have hh := (div_le_iff₀ hw).mp hl'
  have h1 : 1 + 1/(Real.log n)^2 ≤ Real.exp (1/(Real.log n)^2) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_log (by positivity : 0 < 1+ε)]
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact (coarse_rank hs).trans ((mul_le_mul_of_nonneg_right hh hv.le).trans_eq (by ring))

#print axioms all_factors
#print axioms long_far
#print axioms penalty

end ZwsAudit.Box
end
