import ZwsCheckAbelCheby

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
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
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma ticket_prime (hp : p ∈ Nat.primesLE X) :
    weightSum p + ticket (Nat.primesLE X) primeWeight p = weightSum X + primeWeight p := by
  have hx := Nat.mem_primesLE.mp hp
  have h1 : (Nat.primesLE X).filter (· ≤ p) = Nat.primesLE p := by
    ext q
    simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hx.1,h.2⟩,h.1⟩⟩
  have h2 : (Nat.primesLE X).filter (p ≤ ·) =
      insert p ((Nat.primesLE X).filter fun x => ¬ x ≤ p) := by
    ext q
    simp only [mem_insert,mem_filter]
    rcases lt_trichotomy p q with h|rfl|h
    · simp [h.le,h.not_ge,h.ne']
    · simp [hp]
    simp [h.not_ge,h.le,h.ne]
  have hs := sum_filter_add_sum_filter_not (Nat.primesLE X) (· ≤ p) primeWeight
  rw [h1] at hs
  rw [ticket,h2,sum_insert (by simp)]
  unfold weightSum
  linarith only [hs]

lemma ticket_log (hp : p ∈ Nat.primesLE X) :
    ticket (Nat.primesLE X) primeWeight p ≤ log (X/p:ℕ) + (2*toll+2) := by
  have hp1 := (Nat.prime_of_mem_primesLE hp).pos
  have hp2 := (Nat.mem_primesLE.mp hp).1
  have hx : 1 ≤ X/p := (Nat.le_div_iff_mul_le hp1).mpr (by simpa using hp2)
  have hf : (X:ℝ)/p < (X/p:ℕ) + (1:ℝ) := by
    simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using
      Nat.lt_floor_add_one ((X:ℝ)/p)
  have hv : (X:ℝ)/p ≤ (X/p:ℕ) * (2:ℝ) := by
    have ht : (1:ℝ) ≤ (X/p:ℕ) := by exact_mod_cast hx
    linarith
  have hn : 1 ≤ X := le_trans hp1 hp2
  have hh := log_le_log (by positivity) hv
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at hh
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [ticket_prime hp,(abs_le.mp (first_prime hn)).2,(abs_le.mp (first_prime hp1)).1,
    wt_unit p,hh,hu]

#print axioms ticket_prime
#print axioms ticket_log

end ZwsAudit.Abel
end
