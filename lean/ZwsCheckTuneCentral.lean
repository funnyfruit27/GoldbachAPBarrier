import ZwsCheckTuneCalibrate

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def opportunity (n a b : ℕ) := length a b * sigma n

def together (n a b Q : ℕ) := ∑ p ∈ Ioc a b, rest Q p * rest Q (n-p)

def composites (n a b Q : ℕ) :=
  ∑ p ∈ (Ioc a b).filter (fun p => ¬ Nat.Prime p ∧ ¬ Nat.Prime (n-p)),
      profile Q p * profile Q (n-p)

def signed (n a b Q : ℕ) := opportunity n a b + composites n a b Q

def fee (n : ℕ) := 2*toll n + toll n ^ 2

lemma Ready.both_large (h : Ready n Q C T) (hw : Piece n a b) (hp : p ∈ Ioc a b) :
    8*Q < p ∧ 8*Q < n-p := by
  have h1 := h.room (hw.frame h.big h.high)
  have h2 := h.room ((hw.back (by have := h.big;omega)).frame h.big h.high)
  have h3 := mem_Ioc.mp hp
  have h4 := (hw.frame h.big h.high).upper
  unfold reverseCut at h2
  omega

theorem Ready.real_composites (h : Ready n Q C T) (hw : Piece n a b) :
    together n a b Q = composites n a b Q := by
  rw [together,composites,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1,h2⟩ := h.both_large hw hp
  rw [rest_formula h.startQ h1,rest_formula h.startQ h2]
  split_ifs <;> simp_all

lemma Ready.reverse (h : Ready n Q C T) (hw : Piece n a b) :
    |∑ p ∈ Ioc a b, (ZwsAudit.theta (n-p) * profile Q p - sigma n)| ≤
      toll n * bill n a b Q C T := by
  have hf := hw.frame h.big h.high
  have hu := (hw.back (by have := h.big;omega)).frame h.big h.high
  have hz := h.mixed hu _ hu.sorted le_rfl
  unfold bill at hz
  rw [length_back hf,← reflect hf (fun p => ZwsAudit.theta p * profile Q (n-p) - sigma n)] at hz
  refine (le_of_eq ?_).trans hz
  exact congrArg abs (sum_congr rfl fun p hp => by
    rw [Nat.sub_sub_self ((mem_Ioc.mp hp).2.trans hf.ab.2.2)])

theorem Ready.compare (h : Ready n Q C T) (hw : Piece n a b) :
    |exactPairs n a b - signed n a b Q| ≤ fee n * bill n a b Q C T := by
  have hf := hw.frame h.big h.high
  have h1 := h.mixed hf _ hw.sorted le_rfl
  have h2 := h.reverse hw
  have h3 := h.both hf _ hw.sorted le_rfl
  have he : exactPairs n a b - signed n a b Q =
      (∑ p ∈ Ioc a b, (ZwsAudit.theta p * profile Q (n-p) - sigma n)) +
      (∑ p ∈ Ioc a b, (ZwsAudit.theta (n-p) * profile Q p - sigma n)) -
      (∑ p ∈ Ioc a b, (profile Q p * profile Q (n-p) - sigma n)) := by
    rw [half_character,signed,opportunity,length,← h.real_composites hw,together,
      ← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by unfold pairValue rest; ring
  rw [he]
  exact (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h1 h2)) h3).trans_eq
    (by unfold fee; ring))

#print axioms Ready.both_large
#print axioms Ready.real_composites
#print axioms Ready.compare

end ZwsAudit.Tune
end
