import ZwsCheckPrimeMarkEdgeReflect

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

/-- Full against the shortened profile, and the positive square of the shortened one. -/
def crossX (n D p : ℕ) :=
  Tune.profile (standard n) p * leanRatio (standard n) D p
def squareX (n D p : ℕ) := log p * leanRatio (standard n) D p ^ 2
def lapseX (n D p : ℕ) := crossX n D p - squareX n D p

def twinEdge (n D H : ℕ) := (twinSet n).filter fun p =>
  onEdge (standard n) D p ∧ onEdge (standard n) H (n-p)

lemma square_nn (n D p : ℕ) : 0 ≤ squareX n D p :=
  mul_nonneg (log_nn _) (sq_nonneg _)

lemma lapse_factor (hp : 1 ≤ log p) (n D : ℕ) :
    lapseX n D p = edgeRemainder (standard n) D p * leanRatio (standard n) D p := by
  rw [lapseX,crossX,squareX,edgeRemainder,lean_ratio hp]
  have hh : log p ≠ 0 := by linarith
  field_simp

lemma lapse_support (hd : D ≤ 8*standard n) (hp : 1 ≤ log p)
    (ht : ¬ onEdge (standard n) D p) : lapseX n D p = 0 := by
  rw [lapse_factor hp,edgeRemainder,away_profile hd ht,sub_self,zero_mul]

lemma joint_reduce (hn : 4096 ≤ n) (hd : D ≤ 8*standard n) (hh : H ≤ 8*standard n) :
    joint n (lapseX n D) (lapseX n H) =
    ∑ p ∈ twinEdge n D H, lapseX n D p * lapseX n H (n-p) := by
  symm
  refine sum_subset (filter_subset ..) ?_
  intro p hp hv
  have ht := (tunedInfo hn (full n) hp).2.2
  by_cases hl : onEdge (standard n) D p
  · have hr : ¬ onEdge (standard n) H (n-p) := fun h => hv (mem_filter.mpr ⟨hp,hl,h⟩)
    rw [lapse_support hh ht.2.1 hr,mul_zero]
  rw [lapse_support hd ht.1 hl,zero_mul]

lemma joint_algebra (n D H : ℕ) :
    joint n (squareX n D) (squareX n H) - joint n (lapseX n D) (lapseX n H) =
    joint n (crossX n D) (squareX n H) + joint n (crossX n H) (squareX n D) -
    joint n (crossX n D) (crossX n H) := by
  rw [joint_comm n (crossX n H) (squareX n D)]
  simp only [joint,lapseX,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

lemma joint_square_nn (n D H : ℕ) :
    0 ≤ joint n (squareX n D) (squareX n H) :=
  sum_nonneg fun _ _ => mul_nonneg (square_nn ..) (square_nn ..)

#print axioms square_nn
#print axioms lapse_factor
#print axioms lapse_support
#print axioms joint_reduce
#print axioms joint_algebra
#print axioms joint_square_nn

end ZwsAudit.PrimeMark
end
