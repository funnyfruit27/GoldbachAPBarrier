import ZwsCheckPivotColumn

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def gainAt (n : ℕ) (b : Bool) := if b then log n else 1

def coefAt (z : ℕ) (b : Bool) (d : ℕ) := Zero.clean (Crown.screen z) d * gainAt d b

lemma gain_nn (n : ℕ) (b : Bool) : 0 ≤ gainAt n b := by
  cases b
  · exact zero_le_one
  exact log_nn _

lemma coef_le (z : ℕ) (b : Bool) (hd : d ≤ n) :
    |coefAt z b d| ≤ gainAt n b := by
  rw [coefAt,abs_mul,abs_of_nonneg (gain_nn ..)]
  refine (mul_le_of_le_one_left (gain_nn ..) (clean_small ..)).trans ?_
  cases b
  · exact le_rfl
  exact log_order hd

lemma coef_pos (b : Bool) (h : coefAt z b d ≠ 0) :
    Squarefree d ∧ beyond z d := by
  have hc : Zero.clean (Crown.screen z) d ≠ 0 :=
    fun h0 => h (by simp [coefAt,h0])
  unfold Zero.clean at hc
  split at hc
  · rename_i hd
    refine ⟨?_,Crown.screen_pass hd⟩
    by_contra h1
    exact hc (by simp [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h1])
  exact False.elim (hc rfl)

lemma coef_on (b : Bool) (hd : beyond z d) :
    coefAt z b d = mob d * gainAt d b := by
  have h : d.Coprime (Crown.screen z) := by
    by_contra h0
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h0
    exact (hd p hp h1).not_ge (Crown.screen_bound _ p hp h2)
  rw [coefAt,Zero.clean,ite_eq_left h]

#print axioms coef_le
#print axioms coef_pos
#print axioms coef_on

end ZwsAudit.Pivot
end
