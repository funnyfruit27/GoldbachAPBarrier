import ZwsCheckPrimeMarkMovingTransfer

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

def dyad (n : ℕ) := Nat.clog 2 ⌈log n⌉₊
def ceilingLevel (h : ℕ) := Nat.clog 2 (8*(h+4))
def ceilingCut (n h : ℕ) := cut n (ceilingLevel h)

lemma dyad_low (n : ℕ) : log n ≤ (2:ℝ)^dyad n := by
  have hh : ⌈log n⌉₊ ≤ 2^dyad n := Nat.le_pow_clog (by decide) _
  exact (Nat.le_ceil _).trans (by exact_mod_cast hh)

lemma dyad_high (hl : 1 ≤ log n) (hd : 1 ≤ dyad n) : (2:ℝ)^dyad n ≤ 4*log n := by
  have hx : (2:ℕ)^(dyad n-1) < ⌈log n⌉₊ := Nat.pow_lt_of_lt_clog
    (Nat.sub_lt hd (by decide : (0:ℕ) < 1) : dyad n - 1 < Nat.clog 2 ⌈log n⌉₊)
  have ht := (Nat.cast_lt (α:=ℝ)).mpr hx
  push_cast at ht
  have hh := ht.trans (Nat.ceil_lt_add_one (log_nn n))
  have hp : (2:ℝ)^dyad n = 2^(dyad n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hd]
  linarith only [hh,hp,hl]

lemma dyad_grows : Tendsto dyad atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [logNatTop.eventually (eventually_gt_atTop ((2:ℝ)^t))] with n hn
  by_contra! h
  exact hn.not_ge ((dyad_low n).trans (pow_le_pow_right₀ (by norm_num) h.le))

lemma ceiling_range (h : ℕ) : 8*(h+4) ≤ 2^ceilingLevel h ∧ 2^ceilingLevel h < 16*(h+4) := by
  have hh : 8*(h+4) ≤ 2^ceilingLevel h := Nat.le_pow_clog (by decide) _
  have ht : 1 ≤ ceilingLevel h := by
    by_contra! he
    rw [show ceilingLevel h = 0 by omega,pow_zero] at hh
    omega
  have hd : (2:ℕ)^(ceilingLevel h-1) < 8*(h+4) := Nat.pow_lt_of_lt_clog
    (Nat.sub_lt ht (by decide : (0:ℕ) < 1) : ceilingLevel h - 1 < Nat.clog 2 (8*(h+4)))
  have hp := Nat.mul_lt_mul_of_pos_right hd (by decide : 0 < 2)
  rw [← pow_succ,Nat.sub_add_cancel ht] at hp
  exact ⟨hh,by omega⟩

lemma fourth_saving (hs : 100 ≤ s) : 1024*s^4 ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have ht := Nat.pow_le_pow_left (by omega : 6*(s+1) ≤ 7*s) 4
    rw [mul_pow,mul_pow] at ht
    rw [pow_succ (2:ℕ) s]
    omega

lemma tenor_bound (hs : 100 ≤ s) (hu : h ≤ s^2) :
    4*((4*h)*2^ceilingLevel h) ≤ 2^s := by
  have ht : 4 ≤ s^2 := le_trans (by decide : 4 ≤ (100:ℕ)^2) (Nat.pow_le_pow_left hs 2)
  have hv : 2^ceilingLevel h ≤ 32*s^2 := by have := (ceiling_range h).2;omega
  refine le_trans ?_ (fourth_saving hs)
  refine (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hu) hv)).trans ?_
  rw [show 4*(4*s^2*(32*s^2)) = 512*s^4 by ring]
  omega

#print axioms dyad_low
#print axioms dyad_high
#print axioms dyad_grows
#print axioms ceiling_range
#print axioms fourth_saving
#print axioms tenor_bound

end ZwsAudit.PrimeMark
end
