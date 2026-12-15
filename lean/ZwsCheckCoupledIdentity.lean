import ZwsCheckCoupledPiece

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def together (n a b : ℕ) := ∑ p ∈ Ioc a b, splitScore p * splitScore (n-p)

def mainValue (n a b : ℕ) :=
  model n a b + model n (reverseCut n b) (reverseCut n a) - flatDouble n a b

def recoveryValue (n a b : ℕ) := mainValue n a b + together n a b

def jointCost (n a b : ℕ) :=
  correction n a b + correction n (reverseCut n b) (reverseCut n a) - joint n a b

lemma signal_forward (n a b : ℕ) :
    signal n a b = ∑ p ∈ Ioc a b, ZwsAudit.theta p * pulse5 (n-p) := by
  rw [signal,samples,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> simp [hp,ZwsAudit.theta,logWeight]

lemma signal_reverse (hw : Frame n a b) :
    signal n (reverseCut n b) (reverseCut n a) =
      ∑ p ∈ Ioc a b, ZwsAudit.theta (n-p) * pulse5 p := by
  rw [signal_forward,← reflect hw (fun p => ZwsAudit.theta p * pulse5 (n-p))]
  refine sum_congr rfl fun p hp => ?_
  have h1 := (mem_Ioc.mp hp).2.trans hw.ab.2.2
  rw [Nat.sub_sub_self h1]

lemma reconcile (hw : Frame n a b) :
    exactPairs n a b = signal n a b + signal n (reverseCut n b) (reverseCut n a) -
      fullDouble n a b + together n a b := by
  rw [half_character,signal_forward,signal_reverse hw,fullDouble,together,
    ← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1,h2⟩ := hw.both hp
  rw [pairValue,split_exact h1,split_exact h2]
  ring

theorem exact_relation (hn : 72 ≤ n) (hl : 8 ≤ log n) (h : Piece n a b) :
    exactPairs n a b - recoveryValue n a b = jointCost n a b := by
  have hw := h.frame hn hl
  have hv := (h.back (by omega)).frame hn hl
  rw [reconcile hw,recoveryValue,mainValue,jointCost,← cross_formula hw,← cross_formula hv,
    ← comparison hw]
  ring

#print axioms signal_reverse
#print axioms reconcile
#print axioms exact_relation

end ZwsAudit.Coupled
end
