import ZwsCheckPrimeMarkExtendLocal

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

def spill (n K r q : ℕ) := 4 * (K:ℝ)^2 * sparseCharge n q / ((r:ℝ)*q)

lemma spill_nn (n K r q : ℕ) : 0 ≤ spill n K r q := by
  have := sparse_nn n q
  unfold spill
  positivity

lemma sparse_term (hq : q.Prime) (hB : B ≡ n [MOD q])
    (ha : 0 < A) (hA : A ≤ X) (hc : q.Coprime A)
    (hd : d ∣ q*A) (hx : X < d) : |localFourier B d| ≤ sparseCharge n q := by
  have h : q ∣ d := by
    by_contra hh
    have ht := (hq.coprime_iff_not_dvd.mpr hh).symm.dvd_of_dvd_mul_left hd
    exact hx.not_ge ((Nat.le_of_dvd ha ht).trans hA)
  obtain ⟨t,rfl⟩ := h
  have ht := Nat.dvd_of_mul_dvd_mul_left hq.pos hd
  rw [loc_mul B (hc.coprime_dvd_right ht),abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (local_unit B t)).trans (sparse_prime hq hB)

lemma tau_atom (hr : r = 1 ∨ r.Prime) : Rougher.tau r ≤ 2 := by
  rcases hr with h|h
  · rw [h];norm_num [Rougher.tau]
  · simp [Rougher.tau,h.divisors,h.one_lt.ne]

lemma product_tau (hr : r = 1 ∨ r.Prime) (hq : q.Prime) (hc : 1 ≤ c)
    (ht : c ≤ K^2) (hm : m ∣ q*(r*c)) : Rougher.tau m ≤ 4*(K:ℝ)^2 := by
  have hp := hq.pos
  have hj : 0 < r := hr.elim (by omega) Nat.Prime.pos
  have hx : 0 < q*(r*c) := by positivity
  have hh : m.divisors ⊆ (q*(r*c)).divisors := fun _ he =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors he) hm,hx.ne'⟩
  have hl : Rougher.tau c ≤ (K:ℝ)^2 := by
    unfold Rougher.tau
    exact_mod_cast (Nat.card_divisors_le_self c).trans ht
  refine (show Rougher.tau m ≤ Rougher.tau (q*(r*c)) from Nat.cast_le.mpr
    (card_le_card hh)).trans ((tau_mul q (r*c)).trans ?_)
  have hv := (tau_mul r c).trans (mul_le_mul (tau_atom hr) hl (tau_nn _) (by norm_num))
  exact (mul_le_mul (tau_atom (.inr hq)) hv (tau_nn _) (by norm_num)).trans_eq (by ring)

lemma projection_tail (hr : r = 1 ∨ r.Prime) (hq : q.Prime) (hB : B ≡ n [MOD q])
    (hc : 1 ≤ c) (ht : c ≤ K^2) (hA : r*c ≤ X) (hg : q.Coprime (r*c))
    (hm : m ∣ q*(r*c)) (hl : r*q ≤ m) :
    |partialLocal B m X - localMass B m| ≤ spill n K r q := by
  have hp := hq.pos
  have hj : 0 < r := hr.elim (by omega) Nat.Prime.pos
  have h1 : 0 < m := (Nat.mul_pos hj hp).trans_le hl
  have hx := sparse_nn n q
  rw [spill,abs_sub_comm,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (r:ℝ)*q ≤ m)
    (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),← abs_mul,truncated_identity h1]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (fun d hd => sparse_term hq hB (Nat.mul_pos hj hc)
    hA hg ((Nat.dvd_of_mem_divisors (mem_filter.mp hd).1).trans hm) (mem_filter.mp hd).2)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans
    (product_tau hr hq hc ht hm)) hx

#print axioms spill_nn
#print axioms sparse_term
#print axioms tau_atom
#print axioms product_tau
#print axioms projection_tail

end ZwsAudit.PrimeMark
end
