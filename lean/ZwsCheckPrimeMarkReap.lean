import ZwsCheckPrimeMarkNext
import ZwsCheckTwinsPeak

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

lemma peaked :
    ∃ C : ℝ, 0 < C ∧ ∀ {n i l : ℕ}, 2 ≤ n → Even n → 4 ≤ i → 4 ≤ cut n i →
      ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n i) p) → (∀ p ∈ U, l ≤ peak n p) →
        (2:ℝ)^l * U.card * log n^2 ≤ C * capacityAt n * (2:ℝ)^((i+1)*6) := by
  obtain ⟨K,hK,h⟩ := peak_power 2 (by decide)
  refine ⟨26*K,by positivity,?_⟩
  intro n i l hn ev hi hz U hg hl
  have hv := capacity_nonneg hn ev
  have hm := h hn ev hz (mature hi hz) U hg
  rw [show (2:ℕ)^2=4 by decide,Nat.cast_ofNat] at hm
  have hx : (2:ℝ)^l * U.card ≤ ∑ p ∈ U, (2:ℝ)^peak n p := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => pow_le_pow_right₀ (by norm_num) (hl p hp)
  have he := pow_le_pow_left₀ (div_nonneg (log_nn _) (log_nn _))
    (log_ratio (by omega : 1 ≤ n) hz) 6
  rw [← pow_mul] at he
  refine (mul_le_mul_of_nonneg_right (hx.trans hm) (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 26*K*capacityAt n))
  rw [show (6:ℕ)=4+2 by decide,pow_add,div_pow (log n) (log (cut n i)) 2]
  unfold Twins.scale capacityAt
  exact le_of_eq (by ring)

def excessCost (C : ℝ) : ℝ := C*2^42 + C

lemma clipped_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {n i : ℕ}, 2 ≤ n → Even n → 6 ≤ i → 4 ≤ cut n i →
      ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n i) p) →
        (∀ p ∈ U, Twins.both n (cut n 6) p ∨ depthAt i < peak n p) →
        U.card * log n^2 ≤ C * capacityAt n := by
  obtain ⟨C,hC,h⟩ := peaked
  refine ⟨excessCost C,by unfold excessCost;positivity,?_⟩
  intro n i hn ev hi hz U hg hv
  let f := fun p => Twins.both n (cut n 6) p
  have h1 := h (l:=0) hn ev (by decide : 4 ≤ 6) (hz.trans (cut_dec n hi)) (U.filter f)
    (fun _ hp => (mem_filter.mp hp).2) (fun _ _ => Nat.zero_le _)
  have h2 := h (l:=depthAt i) hn ev (by omega : 4 ≤ i) hz (U.filter (fun p => ¬ f p))
    (fun p hp => hg p (mem_filter.mp hp).1)
    (fun p hp => ((hv p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2).le)
  have ht : ((U.filter (fun p => ¬ f p)).card:ℝ) * log n^2 ≤ C * capacityAt n := by
    have hh := capacity_nonneg hn ev
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show (i+1)*6 ≤ depthAt i by unfold depthAt;omega)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^depthAt i)
    rw [← mul_assoc,mul_comm _ (C*capacityAt n)]
    exact h2.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [pow_zero,one_mul] at h1
  rw [← card_filter_add_card_filter_not f,Nat.cast_add,add_mul,excessCost]
  exact (add_le_add h1 ht).trans_eq (by norm_num;ring)

#print axioms peaked
#print axioms clipped_cost

end ZwsAudit.PrimeMark
end
