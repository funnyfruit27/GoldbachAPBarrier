import ZwsCheckPrimeMarkMovingRay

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

def sparseCharge (n q : ℕ) := divides q n + 2/(q:ℝ)

lemma sparse_nn (n q : ℕ) : 0 ≤ sparseCharge n q := by
  unfold sparseCharge divides
  split <;> positivity

lemma small_fourier (B : ℕ) (hq : q.Prime) :
    |localFourier B q| = if q ∣ B then 1 else 1 / ((q:ℝ)-1) := by
  have h := loc_prime B hq (show 0 < 1 by decide)
  rw [pow_one,hq.divisors,sum_pair hq.one_lt.ne,loc_one] at h
  have hu : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  split
  · rename_i hd
    rw [ite_eq_left hd] at h
    rw [show localFourier B q = -1 by linarith]
    norm_num
  · rename_i hd
    rw [ite_eq_right hd] at h
    rw [add_left_cancel h,abs_of_nonneg (by positivity)]

lemma local_unit (B d : ℕ) : |localFourier B d| ≤ 1 := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    rcases (show 1 ≤ k from hk).eq_or_lt with h|h
    · rw [← h,pow_one,small_fourier B hp]
      have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      split
      · exact le_rfl
      exact (div_le_iff₀ (by linarith : (0:ℝ) < p-1)).mpr (by linarith)
    rw [localFourier,coeffpow hp h,zero_mul,abs_zero]
    norm_num
  | coprime a b _ _ h ha hb =>
    rw [loc_mul B h,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

lemma sparse_prime (hq : q.Prime) (hB : B ≡ n [MOD q]) :
    |localFourier B q| ≤ sparseCharge n q := by
  have hd : q ∣ B ↔ q ∣ n := ⟨fun h =>
    Nat.modEq_zero_iff_dvd.mp (hB.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)),fun h =>
    Nat.modEq_zero_iff_dvd.mp (hB.trans (Nat.modEq_zero_iff_dvd.mpr h))⟩
  simp only [small_fourier B hq,sparseCharge,divides,hd]
  have ht : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  split
  · exact le_add_of_nonneg_right (by positivity)
  rw [zero_add]
  apply (div_le_div_iff₀ (by linarith : (0:ℝ) < q-1) (by linarith : (0:ℝ) < q)).mpr
  linarith

def partialLocal (B m X : ℕ) := block X (fun d => Coupled.rate B m d)

lemma truncated_identity (hm : 1 ≤ m) (B X : ℕ) :
    (m:ℝ) * (localMass B m - partialLocal B m X) =
      ∑ d ∈ m.divisors.filter (X < ·), localFourier B d := by
  have hh : (Icc 1 X).filter (fun q => q ∣ m) = m.divisors.filter (· ≤ X) := by
    ext q
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,
      h.2⟩,h.1.1⟩⟩
  have hs : (m:ℝ) * partialLocal B m X =
      ∑ d ∈ m.divisors.filter (· ≤ X), localFourier B d := by
    rw [partialLocal,block,mul_sum,← hh,sum_filter]
    exact sum_congr rfl fun q hq => single_response B hm (mem_Icc.mp hq).1
  rw [mul_sub,hs,← synthesize,sub_eq_iff_eq_add,add_comm]
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not m.divisors (· ≤ X) (localFourier B)).symm

#print axioms sparse_nn
#print axioms small_fourier
#print axioms local_unit
#print axioms sparse_prime
#print axioms truncated_identity

end ZwsAudit.PrimeMark
end
