import ZwsCheckPrimeMarkExtendAxis

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def Economy (n K : ℕ) (C : ℝ) := 1 ≤ K ∧ 0 ≤ C ∧
  1568 * envelope n ^ 3 * log n ≤ K ∧ 2*C*log n ^ 3 ≤ K

lemma economy_at (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Economy n (cut n k) C := by
  have he : 0 < eta k := by unfold eta;positivity
  filter_upwards [cut_ge_nat k 1,env_small 4 (by norm_num : (0:ℝ) ≤ 3136) he,
    cut_large k 3 (2*C)] with n hk hl ht
  refine ⟨hk,hc,?_,ht⟩
  have hp : (n:ℝ)^eta k ≤ 2*(cut n k:ℝ) := by
    have hv : (1:ℝ) ≤ cut n k := by exact_mod_cast hk
    have hx := Nat.lt_floor_add_one ((n:ℝ)^eta k)
    rw [cut_as_power] at hv ⊢
    unfold eta at hx ⊢
    linarith
  have h1 : log n ≤ envelope n := by linarith only [env_big n]
  have := env_nn n
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ envelope n ^ 3)
  linarith only [h2,hl,hp]

lemma standard_sq_le (n : ℕ) : (standard n:ℝ)^2 ≤ √(n:ℝ) := by
  have hx := standard_square (by decide : 2 ≤ 2) n
  rw [← std_cut,← sq] at hx
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hx)

lemma standard_sq_small (h : Ready n (standard n) C T) : (standard n)^2 ≤ start n := by
  exact_mod_cast (standard_sq_le n).trans ((full n).frame h.big h.high).root

lemma small_bill (he : Economy n K C) (Q : ℕ) : Marked.jointCost n Q ≤ (K:ℝ)*Q := by
  have hh := mul_le_mul_of_nonneg_right he.2.2.1 (Nat.cast_nonneg Q)
  unfold Marked.jointCost toll testCost
  push_cast
  linarith only [hh]

lemma small_ap (he : Economy n K C) : axisPrice n C ≤ (K:ℝ) * √(n:ℝ) := by
  have hh := mul_le_mul_of_nonneg_right he.2.2.2 (Real.sqrt_nonneg n)
  unfold axisPrice apErr
  linarith only [hh]

#print axioms economy_at
#print axioms standard_sq_le
#print axioms standard_sq_small
#print axioms small_bill
#print axioms small_ap

end ZwsAudit.PrimeMark
end
