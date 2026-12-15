import ZwsCheckPrimeMarkSharpWindow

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

def sharpCum (n t : ℕ) := sharpMass n 0 t - (t:ℝ)*sigma n

lemma sharp_split (n : ℕ) (hab : a ≤ b) :
    sharpCum n b - sharpCum n a = sharpMass n a b - opportunity n a b := by
  have h : sharpMass n 0 a + sharpMass n a b = sharpMass n 0 b :=
    sum_Ioc_consecutive (pairValue n) (Nat.zero_le a) hab
  rw [sharpCum,sharpCum,←h,opportunity,Tune.length,Nat.card_Ioc,Nat.cast_sub hab]
  ring

lemma sharp_any (n a b : ℕ) :
    |sharpCum n b - sharpCum n a| =
      |sharpMass n (min a b) (max a b) - opportunity n (min a b) (max a b)| := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h,sharp_split n h]
  rw [min_eq_right h,max_eq_left h,abs_sub_comm,sharp_split n h]

lemma sharp_monotone (n : ℕ) (hab : a ≤ b) :
    sharpCum n a - sharpCum n b ≤ ((b:ℝ)-a)*sigma n := by
  have hv : 0 ≤ sharpMass n a b := sum_nonneg fun i _ => pair_nn n i
  have hh := sharp_split n hab
  rw [opportunity,Tune.length,Nat.card_Ioc,Nat.cast_sub hab] at hh
  linarith only [hv,hh]

lemma sharp_sandwich (hn : 2 ≤ n) (ev : Even n) (hs : 0 ≤ C)
    (hlo : a ≤ t) (hhi : t ≤ b) (hw : C*((b:ℝ)-a) ≤ 2*n)
    (hl : C*|sharpCum n a - sharpCum n u| ≤ 3*(n:ℝ))
    (hr : C*|sharpCum n b - sharpCum n u| ≤ 3*(n:ℝ)) :
    C*|sharpCum n t - sharpCum n u| ≤ 5*capacityAt n := by
  have h := sigma_ge hn ev
  have h0 := zero_le_one.trans h
  have hx : (n:ℝ) ≤ capacityAt n := by
    rw [capacityAt]
    exact le_mul_of_one_le_left (by positivity) h
  have hw' := mul_le_mul_of_nonneg_right hw h0
  have hl' := mul_le_mul_of_nonneg_left (sharp_monotone n hlo) hs
  have hr' := mul_le_mul_of_nonneg_left (sharp_monotone n hhi) hs
  have ha := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ t by exact_mod_cast hlo) (mul_nonneg hs h0)
  have hb := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ b by exact_mod_cast hhi) (mul_nonneg hs h0)
  rw [← abs_of_nonneg hs,← abs_mul,abs_le] at hl hr ⊢
  unfold capacityAt at hx ⊢
  constructor <;> linarith only [hl,hr,hx,hw',hl',hr',ha,hb]

#print axioms sharp_split
#print axioms sharp_any
#print axioms sharp_monotone
#print axioms sharp_sandwich

end ZwsAudit.PrimeMark
end
