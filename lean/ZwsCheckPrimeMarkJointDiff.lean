import ZwsCheckPrimeMarkDiffBound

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

abbrev Reader := Finset ℕ → Finset ℕ → ℝ
def rated (f : Reader) := ∀ U V, |f U V| ≤ 1
def jointDiff (f : Reader) (S T : Finset ℕ) :=
  diffAt (fun U => diffAt (f U) T) S
def readFew (h k : ℕ) (f : Reader) : Reader :=
  fun S T => f (fewest h S) (fewest k T)

lemma joint_inverse (f : Reader) (S T : Finset ℕ) :
    ∑ U ∈ S.powerset, ∑ V ∈ T.powerset, jointDiff f U V = f S T := by
  rw [sum_comm]
  simp only [jointDiff,diffAt_invert]

lemma joint_base (f : Reader) : jointDiff f ∅ ∅ = f ∅ ∅ := by simp [jointDiff]

lemma joint_bound {f : Reader} (hf : rated f) (hZ : 1 ≤ Z) (h k : ℕ) (U V : Finset ℕ) :
    |jointDiff (readFew h k f) U V| ≤
      4 * Z^(h+k) * (1+1/Z)^(U.card+V.card) := by
  have hz : 0 < Z := by linarith only [hZ]
  let W := 2 * (1:ℝ) * Z^k * (1+1/Z)^V.card
  have hx : ∀ S, |diffAt (readFew h k f S) V| ≤ W := fun S =>
    diff_bound _ zero_le_one (fun T => hf (fewest h S) (fewest k T))
      (prefix_stable k (f (fewest h S))) hZ V
  have hs : prefixStable h (fun S => diffAt (readFew h k f S) V) := by
    intro S q hq hc
    exact congrArg (fun B => diffAt (fun T => f B (fewest k T)) V) (fewest_stop hq hc)
  have hw : 0 ≤ W := by unfold W;positivity
  refine (diff_bound _ hw hx hs hZ U).trans_eq ?_
  unfold W
  rw [pow_add,pow_add]
  ring

#print axioms joint_inverse
#print axioms joint_base
#print axioms joint_bound

end ZwsAudit.PrimeMark
end
