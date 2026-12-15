import ZwsCheckMarkedRaw

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def bothAt (n a b Q e d : ℕ) :=
  ∑ p ∈ arena n a b, divides e p * divides d (n-p) * baseValue n Q p

def primePart (n a b Q e : ℕ) :=
  ∑ p ∈ Ioc a b, divides e p * ZwsAudit.theta (n-p) * profile Q p

lemma drop_prime (he : 1 < e) (hu : e ≤ Q) (hp : 8*Q < p) (h : e ∣ p) : ¬ p.Prime := by
  intro hh
  rcases (Nat.dvd_prime hh).mp h with h1|h1 <;> omega

lemma joint_eq (h : Ready n Q C T) (hw : Piece n a b) (he : 1 < e) (hd : 1 < d)
    (hx : e*d ≤ Q) :
    bothAt n a b Q e d = rawSum n a b Q e d := by
  have he' : e ≤ Q := (Nat.le_mul_of_pos_right e (by omega : 0<d)).trans hx
  have hd' : d ≤ Q := (Nat.le_mul_of_pos_left d (by omega : 0<e)).trans hx
  rw [bothAt,arena,sum_filter,rawSum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1,h2⟩ := h.both_large hw hp
  by_cases hv : e ∣ p
  · by_cases hy : d ∣ n-p
    · rw [ite_eq_left (And.intro (drop_prime he he' h1 hv) (drop_prime hd hd' h2 hy))]
    simp [divides,hy]
  simp [divides,hv]

theorem joint (h : Ready n Q C T) (hw : Piece n a b) (he : 1 < e) (hd : 1 < d)
    (hx : e*d ≤ Q) :
    |bothAt n a b Q e d| ≤ jointCost n Q := by
  rw [joint_eq h hw he hd hx]
  exact raw_bound h (hw.frame h.big h.high) he (by omega) hx

lemma single_eq (h : Ready n Q C T) (hw : Piece n a b) (he : 1 < e) (hu : e ≤ Q) :
    bothAt n a b Q e 1 = rawSum n a b Q e 1 - primePart n a b Q e := by
  rw [bothAt,arena,sum_filter,rawSum,primePart,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h1 := (h.both_large hw hp).1
  by_cases hh : e ∣ p
  · have hn := drop_prime he hu h1 hh
    by_cases ht : (n-p).Prime <;> simp [divides,hh,hn,ht,ZwsAudit.theta,baseValue,mul_comm]
  simp [divides,hh]

lemma flip_prime (h : Ready n Q C T) (hw : Piece n a b) (he : 1 ≤ e)
    (hu : e * (8*Q) ≤ reverseCut n b) (hc : costs n e Q Z) :
    |primePart n a b Q e| ≤ toll n * APfee n a b Q C Z := by
  have hf := hw.frame h.big h.high
  have hw' := (hw.back (by have := h.big;omega)).frame h.big h.high
  have ht := ap_blend h hw' he hu hc _ hw'.sorted le_rfl
  rw [APfee,length_back hf,← reflect hf (fun p =>
    divides e (n-p) * ZwsAudit.theta p * profile Q (n-p))] at ht
  refine (le_of_eq ?_).trans ht
  exact congrArg abs (sum_congr rfl fun p hp => by
    simp only [Nat.sub_sub_self ((mem_Ioc.mp hp).2.trans hf.ab.2.2)])

#print axioms joint
#print axioms single_eq
#print axioms flip_prime

end ZwsAudit.Marked
end
