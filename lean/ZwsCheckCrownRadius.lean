import ZwsCheckCrownRoot

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

def radius (n i : ℕ) := border n i ^ depthAt i

lemma box_fits_of_powers (hs : x^16 ≤ n) (hb : y ^ 32 ≤ n) :
    x*x*y^4 ≤ standard n := by
  have he : (x*x*y^4)^8 ≤ n^2 := by
    rw [← sq,mul_pow,← pow_mul,← pow_mul,sq]
    exact Nat.mul_le_mul hs hb
  have ht : (x*x*y^4)^4 ≤ n :=
    le_of_not_gt fun ha => by
      have hm := Nat.pow_lt_pow_left ha (by decide : (2:ℕ) ≠ 0)
      rw [← pow_mul] at hm
      exact he.not_gt hm
  rw [std_cut]
  exact le_of_not_gt fun ha => by
    have hi := Nat.pow_le_pow_left (Nat.succ_le_of_lt ha) 4
    exact (brackets n 2).2.not_ge (hi.trans ht)

lemma radius_price (n i : ℕ) :
    radius n i * radius n i * Twins.cut n 5 ^ 4 ≤ standard n := by
  apply box_fits_of_powers _ (brackets n 5).1
  rw [radius,← pow_mul,mul_comm]
  exact border_upper n i

lemma radius_pos (hy : 1 ≤ border n i) : 1 ≤ radius n i :=
  one_le_pow₀ hy

#print axioms box_fits_of_powers
#print axioms radius_price

end ZwsAudit.Crown
end
