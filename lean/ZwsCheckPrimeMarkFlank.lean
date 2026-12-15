import ZwsCheckPrimeMarkThinConst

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

def sideLevel (l u : ℕ) := primaryLevel l - u

lemma side_ge (hu : u ≤ 15*l) : 6 ≤ sideLevel l u := by
  unfold sideLevel primaryLevel
  omega

lemma side_le (l u : ℕ) : sideLevel l u ≤ primaryLevel l := Nat.sub_le ..

lemma side_eq (hu : u ≤ 15*l) : primaryLevel l - sideLevel l u = u := by
  unfold sideLevel primaryLevel
  omega

lemma side_decay (_hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ u : ℕ, u ≤ 15*l →
      C*2^u*widthAt (sideLevel l u) ≤ ε := by
  filter_upwards [exp_gain he C] with l hl u hu
  have ht : l+u ≤ sideLevel l u := by unfold sideLevel primaryLevel;omega
  rw [widthAt,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2^u)
  rw [mul_assoc,← pow_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht) he.le)

#print axioms side_ge
#print axioms side_le
#print axioms side_eq
#print axioms side_decay

end ZwsAudit.PrimeMark
end
