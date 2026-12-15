import ZwsCheckTuneControl

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def fourth (n : ℕ) := √(√(n:ℝ))

def optimum (n j : ℕ) := ⌊fourth n / √(j:ℝ)⌋₊

lemma fourth_sq (n : ℕ) : fourth n ^ 2 = √(n:ℝ) := Real.sq_sqrt (sqrt_nonneg _)
lemma fourth_four (n : ℕ) : fourth n ^ 4 = (n:ℝ) := by
  rw [show 4 = 2*2 by decide,pow_mul,fourth_sq,Real.sq_sqrt (Nat.cast_nonneg n)]

lemma fourth_ge (hn : 4096 ≤ n) : 8 ≤ fourth n := by
  have hh : 64 ≤ √(n:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num;exact hn)
  exact (Real.le_sqrt (by norm_num) (sqrt_nonneg _)).mpr (by norm_num;exact hh)

structure RangeOK (n j : ℕ) : Prop where
  big : 4096 ≤ n
  lo : 1 ≤ j
  hi : (j:ℝ) ≤ √(n:ℝ)

lemma RangeOK.root (h : RangeOK n j) : 1 ≤ √(j:ℝ) ∧ √(j:ℝ) ≤ fourth n :=
  ⟨(le_sqrt (by norm_num) (by positivity)).mpr (by simpa using
    (show (1:ℝ) ≤ j by exact_mod_cast h.lo)),sqrt_le_sqrt h.hi⟩

lemma RangeOK.portion (h : RangeOK n j) : 1 ≤ fourth n / √(j:ℝ) :=
  (one_le_div (zero_lt_one.trans_le h.root.1)).mpr h.root.2

lemma RangeOK.lower (h : RangeOK n j) : 1 ≤ optimum n j :=
  Nat.le_floor (by rw [Nat.cast_one]; exact h.portion)

lemma RangeOK.upper (h : RangeOK n j) : (optimum n j:ℝ) * √(j:ℝ) ≤ fourth n :=
  (le_div_iff₀ (zero_lt_one.trans_le h.root.1)).mp (Nat.floor_le (zero_le_one.trans h.portion))

lemma RangeOK.twice (h : RangeOK n j) :
    fourth n ≤ 2 * (optimum n j:ℝ) * √(j:ℝ) := by
  have hu : (1:ℝ) ≤ optimum n j := by exact_mod_cast h.lower
  have ht : fourth n / √(j:ℝ) < (optimum n j:ℝ) + 1 := Nat.lt_floor_add_one _
  exact (div_le_iff₀ (zero_lt_one.trans_le h.root.1)).mp (by linarith only [ht,hu])

theorem RangeOK.ok (h : RangeOK n j) : permitted n (optimum n j) := by
  have he : (optimum n j:ℝ) ≤ fourth n := (le_mul_of_one_le_right (by positivity)
    h.root.1).trans h.upper
  have hn := fourth_ge h.big
  refine ⟨h.lower,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,← fourth_sq n,pow_two]
  exact mul_le_mul hn he (by positivity) (by linarith)

#print axioms fourth_four
#print axioms RangeOK.twice
#print axioms RangeOK.ok

end ZwsAudit.Tune
end
