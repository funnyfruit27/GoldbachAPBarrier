import ZwsCheckPrimeMarkMovingPower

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

def rangeChoice (n y h A : ℕ) : Prop :=
  (A+1027)*dyad n ≤ h ∧ h ≤ (dyad n)^2 ∧
    2^(4*h) ≤ y ∧ y ≤ ceilingCut n h

lemma binary_under (hn : 1 ≤ n) (ht : (t:ℝ) ≤ log n) : 2^t ≤ n := by
  have hh : 0 < (n:ℝ) := by exact_mod_cast hn
  have hy : (2:ℝ)^t ≤ n := by
    rw [← Real.log_le_log_iff (by positivity) hh,Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [Real.log_two_lt_d9])).trans ht
  exact_mod_cast hy

lemma growing_band (hn : 1 ≤ n) (hl : 1 ≤ log n) (hs : 100 ≤ dyad n)
    (hu : h ≤ dyad n ^ 2) : 2^(4*h) ≤ ceilingCut n h := by
  have hh : (4*((4*h)*2^ceilingLevel h):ℕ) ≤ 2^dyad n := tenor_bound hs hu
  have hx := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hx
  have hv : (((4*h)*2^ceilingLevel h:ℕ):ℝ) ≤ log n := by
    linarith only [hx,dyad_high hl (by omega : 1 ≤ dyad n)]
  have ht := binary_under hn hv
  rw [pow_mul] at ht
  by_contra! he
  exact (brackets n (ceilingLevel h)).2.not_ge
    ((Nat.pow_le_pow_left (Nat.succ_le_of_lt he) _).trans ht)

lemma can_fit (hy : 4 ≤ y) (hh : y ≤ ceilingCut n h) : canPlace n y h := by
  have hv : y^((h+4)*2^3) ≤ n :=
    (Nat.pow_le_pow_right (by omega : 1 ≤ y)
      (by have := (ceiling_range h).1;omega : (h+4)*2^3 ≤ 2^ceilingLevel h)).trans
    ((Nat.pow_le_pow_left hh _).trans (brackets n (ceilingLevel h)).1)
  rw [pow_mul] at hv
  rw [canPlace,std_cut]
  refine ⟨hy,?_⟩
  by_contra! he
  exact (brackets n 3).2.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt he) _).trans hv)

lemma price_fit (hr : rangeChoice n y h A) (hl : 1 ≤ log n) (hs : 1 ≤ dyad n) :
    canPlace n y h ∧ y ≤ n ∧ log n^(A+1+1026) ≤ (2:ℝ)^h := by
  have hp : 1 ≤ h := le_trans (Nat.mul_pos (by omega : 0 < A+1027) hs) hr.1
  have hy : 4 ≤ y := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2 ≤ 4*h)).trans hr.2.2.1
  refine ⟨can_fit hy hr.2.2.2,hr.2.2.2.trans (cut_below n _),?_⟩
  refine (pow_le_pow_left₀ (zero_le_one.trans hl) (dyad_low n) _).trans ?_
  rw [← pow_mul,mul_comm,show A+1+1026 = A+1027 by omega]
  exact pow_le_pow_right₀ (by norm_num) hr.1

#print axioms binary_under
#print axioms growing_band
#print axioms can_fit
#print axioms price_fit

end ZwsAudit.PrimeMark
end
