import ZwsCheckRougherTau

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def inclusion (M d : ℕ) : ℝ := if d ∣ M then mob d else 0
def gate (M m : ℕ) : ℝ := if m.Coprime M then 1 else 0

lemma inclusion_rules (M Q : ℕ) : Rules Q (inclusion M) := by
  refine ⟨by simp [inclusion],?_⟩
  calc
    _ ≤ ∑ _ ∈ Icc 1 Q, (1:ℝ) := by
      refine sum_le_sum fun e _ => ?_
      rw [inclusion]
      split
      · exact Zero.mob_le _
      simp
    _ = _ := by simp

lemma complete (hm : 1 ≤ m) (M : ℕ) :
    gate M m = tally (inclusion M) m := by
  have hg := Nat.gcd_pos_of_pos_left M hm
  have hh : (m.divisors.filter fun d => d ∣ M) = (m.gcd M).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,hg.ne'⟩,fun h => ⟨⟨h.1.1,by omega⟩,h.1.2⟩⟩
  simp only [tally,inclusion,← sum_filter,hh,gate,Nat.Coprime]
  split
  · rename_i h
    simp [h]
  exact (mobius_zero (by omega)).symm

def dropped (M Q d : ℕ) : ℝ := if Q < d ∧ d ∣ M then 1 else 0

lemma dropped_nn (M Q d : ℕ) : 0 ≤ dropped M Q d := by unfold dropped;split <;> norm_num

lemma stencil_formula (hm : 1 ≤ m) (M Q : ℕ) :
    stencil Q (inclusion M) m = ∑ d ∈ m.divisors, if d ≤ Q then inclusion M d else 0 := by
  have he : (Icc 1 Q).filter (fun e => e ∣ m) = m.divisors.filter (fun d => d ≤ Q) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,h.2⟩,h.1.1⟩⟩
  simp only [stencil,divides,mul_ite,mul_one,mul_zero,← sum_filter,he]

lemma gap_sq (hm : 1 ≤ m) (M Q : ℕ) :
    (gate M m - stencil Q (inclusion M) m)^2 ≤ tally (dropped M Q) m * tau m := by
  rw [← sq_abs,sq]
  have h1 : |gate M m - stencil Q (inclusion M) m| ≤ tally (dropped M Q) m := by
    rw [complete hm,stencil_formula hm,tally,tally,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ => ?_)
    by_cases hd : d ≤ Q
    · simp [hd,dropped,not_lt.mpr hd]
    simp only [ite_eq_right hd,sub_zero,inclusion,dropped,lt_of_not_ge hd,true_and]
    split
    · exact Zero.mob_le _
    simp
  have h2 : tally (dropped M Q) m ≤ tau m := by
    have hh : tau m = ∑ _ ∈ m.divisors, (1:ℝ) := by simp [tau]
    rw [hh]
    exact sum_le_sum fun d _ => by unfold dropped;split <;> norm_num
  exact mul_le_mul h1 (h1.trans h2) (abs_nonneg _) ((abs_nonneg _).trans h1)

#print axioms inclusion_rules
#print axioms complete
#print axioms gap_sq

end ZwsAudit.Rougher
end
