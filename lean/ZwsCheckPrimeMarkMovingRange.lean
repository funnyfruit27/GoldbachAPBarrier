import ZwsCheckPrimeMarkMovingTarget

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

def tunedLevel (n : ℕ) := dyad n / 2
def tunedCut (n : ℕ) := cut n (tunedLevel n)

def TestRange (n i h k A : ℕ) : Prop :=
  rangeChoice n (cut n i) h A ∧ (h+4)*2^k ≤ 2^i ∧ 2^(6*h) ≤ cut n i

lemma test_geometry (hs : 100 ≤ s/2) (hk : 2^k ≤ s/2) :
    (s^2+4)*2^k ≤ (2:ℕ)^(s/2) ∧
    8*(s^2+4) ≤ 2^(s/2) ∧ 4*(6*s^2*2^(s/2)) ≤ 2^s := by
  let t := s/2
  have h0 : 100 ≤ t := hs
  have h1 : 4 ≤ t^2 :=
    le_trans (by decide : 4 ≤ (100:ℕ)^2) (Nat.pow_le_pow_left h0 _)
  have h2 : s^2+4 ≤ 16*t^2 := by
    have hh := Nat.pow_le_pow_left (by unfold t;omega : s ≤ 3*t) 2
    rw [mul_pow] at hh
    omega
  have h3 : t ≤ t^2 := by nlinarith only [h0]
  have h4 : t^2 ≤ t^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h5 := fourth_saving h0
  change _ ≤ 2^t ∧ _ ≤ 2^t ∧ 4*(6*s^2*2^t) ≤ 2^s
  refine ⟨?_,by omega,?_⟩
  · refine (Nat.mul_le_mul h2 (hk.trans h3)).trans ?_
    rw [show 16*t^2*t^2 = 16*t^4 by ring]
    omega
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right (2^t) (by omega : 4*(6*s^2) ≤ 2^t)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold t;omega)

lemma test_big (hn : 1 ≤ n) (hl : 1 ≤ log n) (hs : 200 ≤ dyad n)
    (hk : 2^k ≤ dyad n / 2) :
    2^(6*sweepDepth n) ≤ tunedCut n := by
  have ht := (test_geometry (by omega : 100 ≤ dyad n / 2) hk).2.2
  have hx := (Nat.cast_le (α:=ℝ)).mpr ht
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hx
  have hv : ((6*sweepDepth n*2^tunedLevel n:ℕ):ℝ) ≤ log n := by
    unfold sweepDepth tunedLevel
    linarith only [hx,dyad_high hl (by omega : 1 ≤ dyad n)]
  have hh := binary_under hn hv
  rw [pow_mul] at hh
  by_contra! he
  exact (brackets n (tunedLevel n)).2.not_ge
    ((Nat.pow_le_pow_left (Nat.succ_le_of_lt he) _).trans hh)

theorem test_exists (k A : ℕ) :
    ∀ᶠ n : ℕ in atTop, TestRange n (tunedLevel n) (sweepDepth n) k A := by
  filter_upwards [moving_exists A,eventually_ge_atTop 1,logNatTop.eventually (eventually_ge_atTop 1),
    dyad_grows.eventually (eventually_ge_atTop 200),
    dyad_grows.eventually (eventually_ge_atTop (2*2^k))] with n ha hn hl hs hk
  have ht : 2^k ≤ dyad n/2 := by omega
  have hh := test_big hn hl hs ht
  obtain ⟨h1,h2,_⟩ := test_geometry (by omega : 100 ≤ dyad n/2) ht
  have hi : ceilingLevel (sweepDepth n) ≤ tunedLevel n :=
    Nat.clog_le_of_le_pow h2
  refine ⟨ha.2 _ (mem_Icc.mpr ⟨?_,cut_dec n hi⟩),h1,hh⟩
  exact (Nat.pow_le_pow_right (by decide) (by omega : 4*sweepDepth n ≤ 6*sweepDepth n)).trans hh

#print axioms test_geometry
#print axioms test_big
#print axioms test_exists

end ZwsAudit.PrimeMark
end
