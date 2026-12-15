import ZwsCheckProductBoxRange

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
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

lemma smallest_right (hp : p.Prime) (h : p ∣ r*s*t) (hy : 10 ≤ y)
    (hu : eligible y r s t) : r ≤ p := by
  obtain ⟨_,h1,h2,_⟩ := part_steps hy hu
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp (in_slice.mp hu.1).1).mp h |>.symm.le
    rw [(Nat.prime_dvd_prime_iff_eq hp (in_slice.mp hu.2.1).1).mp h]
    exact h1.le
  rw [(Nat.prime_dvd_prime_iff_eq hp (t_prime hu)).mp h]
  exact h1.le.trans h2.le

lemma next_right (hp : p.Prime) (h : p ∣ s*t) (hy : 10 ≤ y)
    (hu : eligible y r s t) : s ≤ p := by
  rcases hp.dvd_mul.mp h with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hp (in_slice.mp hu.2.1).1).mp h]
  rw [(Nat.prime_dvd_prime_iff_eq hp (t_prime hu)).mp h]
  exact (part_steps hy hu).2.2.1.le

lemma canonical (hy : 10 ≤ y) (h1 : eligible y r s t) (h2 : eligible y a b c)
    (he : r*s*t = a*b*c) : r = a ∧ s = b ∧ t = c := by
  have hr := (in_slice.mp h1.1).1
  have ha := (in_slice.mp h2.1).1
  have hre : r = a := le_antisymm
    (smallest_right ha (by rw [he];exact dvd_mul_of_dvd_left (dvd_mul_right a b) c) hy h1)
    (smallest_right hr (by rw [← he];exact dvd_mul_of_dvd_left (dvd_mul_right r s) t) hy h2)
  subst a
  rw [mul_assoc,mul_assoc] at he
  have hx := Nat.eq_of_mul_eq_mul_left hr.pos he
  have hs := (in_slice.mp h1.2.1).1
  have hb := (in_slice.mp h2.2.1).1
  have hse : s = b := le_antisymm (next_right hb (by rw [hx];exact dvd_mul_right ..) hy h1)
    (next_right hs (by rw [← hx]; exact dvd_mul_right ..) hy h2)
  subst b
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left hs.pos hx⟩

#print axioms smallest_right
#print axioms canonical

end ZwsAudit.ProductBox
end
