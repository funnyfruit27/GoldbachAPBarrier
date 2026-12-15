import ZwsCheckProductBoxShape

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

lemma first_few (hr : r.Prime) (hs : s.Prime) (hd : d ∣ r*s) (hu : d < r*s) :
    d = 1 ∨ d = r ∨ d = s := by
  by_cases h : r ∣ d
  · obtain ⟨a,rfl⟩ := h
    have h1 := (Nat.dvd_prime hs).mp (Nat.dvd_of_mul_dvd_mul_left hr.pos hd)
    rcases h1 with h1|h1
    · exact Or.inr (Or.inl (by rw [h1,mul_one]))
    exact (hu.ne (by rw [h1])).elim
  have gh := (hr.coprime_iff_not_dvd.mpr h).symm
  exact ((Nat.dvd_prime hs).mp (gh.dvd_of_dvd_mul_left hd)).imp_right Or.inr

lemma small_three (he : eligible y r s t) (hd : d ∈ (r*s*t).divisors)
    (h1 : d < r*s) (h2 : d < t) :
    d = 1 ∨ d = r ∨ d = s := by
  obtain ⟨hv,hx⟩ := Nat.mem_divisors.mp hd
  have hh : ¬t ∣ d := fun ha =>
    h2.not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hv (Nat.pos_of_ne_zero hx)) ha)
  exact first_few (in_slice.mp he.1).1 (in_slice.mp he.2.1).1
    (((t_prime he).coprime_iff_not_dvd.mpr hh).symm.dvd_of_dvd_mul_right hv) h1

lemma divisor_triad (hy : 10 ≤ y) (he : eligible y r s t) (hd : d ∈ (r*s*t).divisors)
    (hu : d ≤ y^18) : d = 1 ∨ d = r ∨ d = s := by
  have h0 : 1 ≤ y := by omega
  have h1 : y^18 < r*s := by
    have h2 : y^18 ≤ y^9*y^11 := by rw [← pow_add];exact Nat.pow_le_pow_right h0 (by decide)
    exact h2.trans_lt (Nat.mul_lt_mul_of_lt_of_lt (in_slice.mp he.1).2.1
      (in_slice.mp he.2.1).2.1)
  have h3 : y^18 < t := (Nat.pow_le_pow_right h0 (by decide : 18 ≤ 42)).trans_lt
    (part_steps hy he).2.2.2
  exact small_three he hd (hu.trans_lt h1) (hu.trans_lt h3)

#print axioms first_few
#print axioms small_three
#print axioms divisor_triad

end ZwsAudit.ProductBox
end
