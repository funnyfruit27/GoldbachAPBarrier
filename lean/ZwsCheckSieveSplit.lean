import ZwsCheckSieveScreen

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {u v : ℝ} {P : Finset ℕ}

def signedSet (n a b : ℕ) (P : Finset ℕ) (s : ℝ) :=
  (sifted n (samples a b) P).filter (fun p => shifted n p = s)
def Balance (n a b : ℕ) (P : Finset ℕ) (ε : ℝ) : Prop :=
  ∀ s : ℝ, |s| = 1 → |2 * ((signedSet n a b P s).card : ℝ) - model n a b P| ≤
    ε * model n a b P

theorem bias_count (hw : Window n a b) (P : Finset ℕ) (ht : |t| = 1) :
    sift n (samples a b) P (bias n t) = 2 * ((signedSet n a b P t).card : ℝ) := by
  let S := sifted n (samples a b) P
  calc
    _ = ∑ p ∈ S, if shifted n p = t then (2:ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have hu := shifted_abs hw (mem_filter.mp hp).1
      rw [abs_eq (by norm_num : (0:ℝ)≤1)] at ht hu
      unfold bias
      rcases ht with rfl|rfl <;> rcases hu with h|h <;> norm_num [h]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl

theorem balanced (H : SmallAP) (hu : 0 < u) (hv : 0 ≤ v)
    (huv : u+v < gain) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b → LongEnough n a b v →
    ∀ m : ℕ, budget m ≤ 1/2 → ∀ P ⊆ head (radius n m u), Balance n a b P (2*budget m+ε) := by
  filter_upwards [screened H hu hv huv hε] with n hn
  intro he a b hw hl m hm P hP s hs
  rw [← bias_count hw P hs]
  exact hn he hw hl m hm P hP s hs.le

def depth (n : ℕ) := Real.log n ^ (1/200000:ℝ)

theorem budget31 : budget 31 ≤ 41/100000 := by
  have he : Real.exp 32 ≤ (3:ℝ)^32 := by
    rw [show (32:ℝ) = (↑(32:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  unfold budget
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num at he ⊢
  linarith

theorem fixed_power (H : SmallAP) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b → LongEnough n a b (1/8192) →
    ∀ P ⊆ head (depth n), Balance n a b P (1/1000) := by
  filter_upwards [balanced H (by norm_num : (0:ℝ)<13/20000)
    (by norm_num : (0:ℝ)≤1/8192) (by norm_num [gain])
    (by norm_num : (0:ℝ)<1/10000)] with n hn
  intro he a b hw hl P hp s hs
  have hr : radius n 31 (13/20000) = depth n := by norm_num [radius,depth]
  rw [← hr] at hp
  have hd : 1 < Real.log n := by linarith [hw.high]
  have ht := prime_head_cutoff
    (zero_lt_one.trans (radius_pos hd 31 (by norm_num : (0:ℝ)<13/20000))) hp
  have h0 := model_nonneg hw he (P:=P) (fun p hv => (ht p hv).1)
  have hu := hn he hw hl 31 (budget31.trans (by norm_num)) P hp s hs
  exact hu.trans (mul_le_mul_of_nonneg_right (by linarith [budget31]) h0)

#print axioms bias_count
#print axioms balanced
#print axioms budget31
#print axioms fixed_power

end ZwsAudit.Sieve
end
