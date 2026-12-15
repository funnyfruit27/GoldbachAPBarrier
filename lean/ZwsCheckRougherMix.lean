import ZwsCheckRougherFee

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile
open scoped Topology
open ZwsAudit.Hinge hiding band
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {u : ℕ → ℝ}

structure Rules (Q : ℕ) (u : ℕ → ℝ) : Prop where
  unit : u 1 = 1
  price : ∑ e ∈ Icc 1 Q, |u e| ≤ Q

def stencil (Q : ℕ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ e ∈ Icc 1 Q, u e * divides e m

lemma Rules.prime (hu : Rules Q u) (hq : 1 ≤ Q) (hp : p.Prime) (hx : Q < p) :
    stencil Q u p = 1 := by
  unfold stencil
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hq⟩)]
  · simp [hu.unit,divides]
  intro e he hne
  have hh : ¬e ∣ p := fun he' =>
    ((mem_Icc.mp he).2.trans_lt hx).ne ((Nat.dvd_prime hp).mp he' |>.resolve_left hne)
  simp [divides,hh]

def filtered (Q : ℕ) (u : ℕ → ℝ) (m : ℕ) := stencil Q u m * log m

lemma Rules.evaluate (hu : Rules Q u) (h : Ready n Q C T) (hw : Frame n a b) :
    stable a b (fun p => filtered Q u (n-p) * rest Q p) (screenFee n Q C) := by
  intro j ha hb
  have hs : 0 ≤ testCharge n Q C * (2*log n) :=
    mul_nonneg (test_nn h) (mul_nonneg (by norm_num) (log_nn _))
  rw [screenFee]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu.price hs)
  simp only [filtered,stencil,sum_mul]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ?_)
  have h1 := descending n b (test_nn h) (rest_count h hw (mem_Icc.mp he).1 (mem_Icc.mp he).2)
    j ha hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (abs_nonneg (u e)))
  rw [← abs_mul,mul_sum]
  exact le_of_eq (congrArg abs (sum_congr rfl fun p _ => by ring))

def restricted (n a b Q : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter (fun p => ¬Nat.Prime p ∧ ¬Nat.Prime (n-p)),
    profile Q p * filtered Q u (n-p)

theorem Rules.identity (hu : Rules Q u) (h : Ready n Q C T) (hw : Piece n a b) :
    restricted n a b Q u =
      ∑ p ∈ Ioc a b, (filtered Q u (n-p) - ZwsAudit.theta (n-p)) * rest Q p := by
  rw [restricted,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1,h2⟩ := h.both_large hw hp
  rw [rest_formula h.startQ h1]
  by_cases hp' : p.Prime
  · simp [hp']
  by_cases hm : (n-p).Prime
  · simp [hm,filtered,hu.prime h.startQ hm (by omega),ZwsAudit.theta]
  simp [hp',hm,ZwsAudit.theta,mul_comm]

#print axioms Rules.prime
#print axioms Rules.evaluate
#print axioms Rules.identity

end ZwsAudit.Rougher
end
