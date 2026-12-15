import ZwsCheckPrimeMarkLevels
import ZwsCheckPrimeMarkScale

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

structure PairRange (n Y D E : ℕ) : Prop where
  large : 4096 ≤ n
  high : 4 ≤ cut n 6
  size : 4 ≤ E
  first : cut n 6 ≤ Y
  second : Y ≤ D
  bound : D ≤ standard n
  cover : standard n ≤ Y^2
  space : Y*E ≤ D
  low : Y*4 ≤ standard n
  largeSquare : cut n 6 ^ 2 ≤ D
  close : standard n ^ 2 ≤ Y^2 * D

lemma fourth_drop (n k : ℕ) : cut n (k+2) ^ 4 ≤ cut n k := by
  have he (t : ℕ) : cut n (t+1)^2 ≤ cut n t := by
    rw [Twins.cut,sq];exact Nat.sqrt_le _
  rw [show 4=2*2 by rfl,pow_mul]
  exact (Nat.pow_le_pow_left (he (k+1)) 2).trans (he k)

lemma enlarged (hk : 6 ≤ k) (hz : 4 ≤ cut n k) :
    cut n 6^4 ≤ ceilingAt n k := by
  have h1 : cut n k ≤ cut n 6 := cut_dec n hk
  have hh := hz.trans h1
  refine (Nat.le_div_iff_mul_le (show 0 < cut n k ^ 4 by positivity)).mpr ?_
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 4)).trans ?_
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by omega : 0 < cut n 6) (by decide)).trans (scale_far n)

theorem comfortable (hk : 6 ≤ k) (hkl : k+2 ≤ i) (hn : 4096 ≤ n) (hz : 4 ≤ cut n i) :
    PairRange n (ceilingAt n k) (ceilingAt n i) (cut n k) := by
  let X := cut n 6
  let Y := ceilingAt n k
  let D := ceilingAt n i
  let B := cut n k
  let Q := standard n
  have hi : 6 ≤ i := by omega
  have hb : 4 ≤ B := hz.trans (cut_dec n (by omega : k ≤ i))
  have hx : B ≤ X := cut_dec n hk
  have hX : 4 ≤ X := hb.trans hx
  have hy : X ≤ Y := (scale_safe hk hb).1
  have hD : X^4 ≤ D := enlarged hi hz
  have hB : 0 < B := by omega
  have hY : 1 ≤ Y := by omega
  have hT : Y * B^4 ≤ Q := Nat.div_mul_le_self .. 
  have hg : Y * B ≤ D := by
    refine (Nat.le_div_iff_mul_le (by positivity : 0 < cut n i ^ 4)).mpr ?_
    have hr : cut n i ^4 ≤ B := (Nat.pow_le_pow_left (cut_dec n hkl) 4).trans (fourth_drop n k)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left B hr).trans
      (by rw [← sq];exact Nat.pow_le_pow_right hB (by decide : 2 ≤ 4)))).trans hT
  have hq : Q ≤ 2 * Y * X^4 := by
    have ht : Q < (Y+1)*B^4 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < B^4)).mp
      (Nat.lt_succ_self _)
    exact ht.le.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hx _))
  have hd4 : Q^2 ≤ Y^2 * D := by

    have hc : 4*X^8 ≤ D := by
      refine (Nat.le_div_iff_mul_le (by positivity : 0 < cut n i ^ 4)).mpr ?_
      have ha : cut n i ≤ X := cut_dec n hi
      refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ hX) (Nat.pow_le_pow_left ha _)).trans ?_
      rw [show X * X^8 * X^4 = X^13 by ring]
      exact (Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 13 ≤ 16)).trans (scale_far n)
    exact (Nat.pow_le_pow_left hq 2).trans
      ((le_of_eq (by ring : (2*Y*X^4)^2 = Y^2*(4*X^8))).trans (Nat.mul_le_mul_left _ hc))
  exact ⟨hn,hX,hb,hy,(Nat.le_mul_of_pos_right Y hB).trans hg,
    (scale_safe hi hz).2.1,(scale_safe hk hb).2.2,hg,
    (Nat.mul_le_mul_left Y (hb.trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _))).trans hT,
    (Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 2 ≤ 4)).trans hD,hd4⟩

#print axioms fourth_drop
#print axioms enlarged
#print axioms comfortable

end ZwsAudit.PrimeMark
end
