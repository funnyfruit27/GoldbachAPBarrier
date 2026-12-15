import ZwsCheckSweepCompare

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def west (c : Bool) (D : ℕ) := if c then 1 else D
def east (c : Bool) (D : ℕ) := if c then D else 1

def blendCost (i : ℕ) := 2 * (factorCost i)^2 * log 4

lemma pair_cost (hw : Piece n a b) (hp : p ∈ kept n i j a b) (hl : 0 < log n)
    (D : ℕ) (c : Bool) :
    |probe n (west c D) p * probe n (east c D) (n-p) * modelValue n p -
      plain (standard n) p * plain D (atSide c n p)| ≤ blendCost i * log n := by
  have hx : node n i p := node_at hw hp false
  have hy : node n i (n-p) := node_at hw hp true
  have h1 := compare_probe (node_at hw hp c) hy hl D
  have h2 := plain_cap hx (standard n)
  have h3 := cost_pos i
  have h4 : 0 < factorCost i * log n := by positivity
  have hh : probe n (west c D) p * probe n (east c D) (n-p) =
      probe n D (atSide c n p) := by
    cases c
    · simp [west,east,atSide,probe_one n hy.1]
    simp [west,east,atSide,probe_one n hx.1]
  rw [hh,modelValue,mul_left_comm (probe n D _),← mul_sub,abs_mul]
  exact (mul_le_mul h2 h1 (abs_nonneg _) h4.le).trans_eq (by unfold blendCost;ring)

def interaction (n D : ℕ) (c : Bool) (p : ℕ) :=
  plain (standard n) p * plain D (atSide c n p)

def dot (n i j a b D : ℕ) (c : Bool) :=
  ∑ p ∈ kept n i j a b, interaction n D c p

lemma dot_error (hw : Piece n a b) (hl : 0 < log n) (i j D : ℕ) (c : Bool) :
    |paired n i j a b (west c D) (east c D) - dot n i j a b D c| ≤
      (kept n i j a b).card * (blendCost i * log n) := by
  rw [paired,dot,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => pair_cost hw hp hl D c)

#print axioms dot_error

end ZwsAudit.Sweep
end
