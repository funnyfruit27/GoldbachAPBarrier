import ZwsCheckSieveMiddle
import ZwsCheckSieveThin

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {P : Finset ℕ} {v : ℝ}

theorem density_pos (he : Even n) (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < density (localMass n) P := by
  refine prod_pos fun p hp => ?_
  linarith [(mass_bounds he (hP p hp)).2.1]

theorem model_pos (hw : Window n a b) (hl : LongEnough n a b v)
    (he : Even n) (hP : ∀ p ∈ P, Nat.Prime p) : 0 < model n a b P := by
  have hx : 0 < Real.log n := by linarith [hw.high]
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := hw.large; omega)
  have hu : 0 < unitScale n v := by unfold unitScale; positivity
  exact mul_pos (hu.trans_le (unit_le hw hl)) (density_pos he hP)

theorem main_sigma (hv : v < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b → LongEnough n a b v →
    ∀ P ⊆ head (Real.log n),
      sigma n * n / Real.log n ^ 2 ≤ ε * model n a b P := by
  obtain ⟨c,hc,h⟩ := density_uniform
  filter_upwards [h,reserve_small 1 (mul_pos hε hc) (sub_pos.mpr hv)] with n hn ht
  intro he a b hw hl P hP
  have hx : 0 < Real.log n := by linarith [hw.high]
  have hy : 0 < Real.log (Real.log n) := Real.log_pos (by linarith [hw.high])
  have hs : 0 < sigma n := by rw [sigma_eq]; exact singularSeries_pos _
  have hd := hn he P hP
  have hv' : sigma n ≤ (ε * density (localMass n) P) * Real.log n ^ (1-v) := by
    apply le_of_mul_le_mul_left _ hy
    refine (show Real.log (Real.log n)*sigma n ≤ ε*c*(Real.log n)^(1-v)*sigma n from
      mul_le_mul_of_nonneg_right (by simpa using ht) hs.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hd (mul_pos hε (Real.rpow_pos_of_pos hx (1-v))).le]
  calc
    _ ≤ (ε*density (localMass n) P) * Real.log n ^ (1-v) * n / Real.log n ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg n)) (sq_nonneg _)
    _ = (ε*density (localMass n) P) * unitScale n v := by
      rw [unitScale, Real.rpow_sub hx, Real.rpow_one]
      field_simp
    _ ≤ _ := by
      rw [model]
      have hv0 := density_pos he (P:=P) (fun _ hp => (Nat.mem_primesLE.mp (hP hp)).2)
      nlinarith only [mul_le_mul_of_nonneg_left (unit_le hw hl) (mul_pos hε hv0).le]

theorem thin_upper (hv : v < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      ∀ {a b : ℕ}, Upper n a b → LongEnough n a b v →
      ∀ P ⊆ head (Real.log n), ((primeSide n a b P).card : ℝ) ≤ ε * model n a b P := by
  filter_upwards [main_sigma hv hε, eventually_gt_atTop 1,
    logNatTop.eventually (eventually_ge_atTop 10)] with n hm hn hl
  intro he hc a b hw ht P hp
  exact (Nat.cast_le.mpr (card_le_card (primeSide_sub hw P))).trans
    ((hits_thin hn hl hc).trans (hm he hw.1 ht P hp))

#print axioms model_pos
#print axioms main_sigma
#print axioms thin_upper

end ZwsAudit.Sieve
end
