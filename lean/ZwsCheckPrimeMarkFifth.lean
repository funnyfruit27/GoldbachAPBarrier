import ZwsCheckPrimeMarkBill
import ZwsCheckPrimeMarkFew
import ZwsCheckPrimeMarkDecay

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

lemma steep (hk : 6 ≤ k) (hz : 4 ≤ cut n k) : 4 * ceilingAt n k < standard n := by
  have hh := hz.trans ((cut_dec n hk).trans (scale_safe hk hz).1)
  have he : 4 < cut n k ^ 4 := lt_of_lt_of_le (by decide : 4 < (4:ℕ)^4)
    (Nat.pow_le_pow_left hz 4)
  rw [mul_comm]
  exact (Nat.mul_lt_mul_of_pos_left he (by omega : 0 < ceilingAt n k)).trans_le
    (Nat.div_mul_le_self ..)

lemma fifth (hp : node n i p) (hu : 4*Y < standard n) (hz : ¬ beyond Y p)
    (hm : 4 ≤ (marked (standard n) p).card) : 5 ≤ num p := by
  by_contra! hh
  have h4 : num p ≤ 4 := by omega
  have he : marked (standard n) p = p.primeFactors :=
    Finset.eq_of_subset_of_card_le (filter_subset ..) (h4.trans hm)
  simp only [beyond,not_forall,not_lt] at hz
  obtain ⟨r,hr,hd,hy⟩ := hz
  have hx := Nat.mem_primeFactors.mpr ⟨hr,hd,hp.1.ne'⟩
  let S := p.primeFactors.erase r
  have hl : S.card ≤ 3 := by
    unfold S
    unfold num at h4
    rw [card_erase_of_mem hx]
    omega
  have hs : p = r * ∏ d ∈ S, d := by
    unfold S
    rw [
      Finset.mul_prod_erase _ (fun d : ℕ => d) hx,Nat.prod_primeFactors_of_squarefree hp.2.2.2.1]
  have hb : 0 < standard n := by omega
  have h1 : (∏ d ∈ S, d) ≤ (standard n)^3 := by
    have ha : (∏ d ∈ S, d) ≤ ∏ _d ∈ S, standard n := by
      refine Finset.prod_le_prod fun d h => ?_
      have hv := (mem_erase.mp h).2
      rw [← he] at hv
      exact (mem_filter.mp hv).2
    rw [prod_const] at ha
    exact ha.trans (Nat.pow_le_pow_right hb hl)
  have h2 : (standard n)^4 ≤ n := by rw [std_cut]; exact (brackets n 2).1
  have h3 : 4*p < (standard n)^4 := by
    rw [hs,← mul_assoc,show standard n ^ 4 = standard n * standard n ^ 3 by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hy) h1).trans_lt
      (Nat.mul_lt_mul_of_pos_right hu (by positivity))
  exact h3.not_ge (h2.trans hp.2.2.1)

def tall (n p : ℕ) : Prop := 4 ≤ (marked (standard n) p).card ∧ 5 ≤ num p
def weight5 (n Y D p : ℕ) := if tall n p then incomeAt n Y D p else 0

theorem split_cost (z0 : PairRange n Y D E) (hu : 4*Y < standard n) (hp : node n i p) :
    weight5 n Y D p ≤ incomeAt n Y D p + cutTax n Y p + 2 * (spike n D E p * log n ^ 2) := by
  have hs := tax_nn n Y p
  have hv : 0 ≤ 2 * (spike n D E p * log n ^ 2) :=
    mul_nonneg (by norm_num) (mul_nonneg (spike_nn ..) (sq_nonneg _))
  rw [weight5]
  split
  · linarith only [hs,hv]
  rename_i hx
  have hz := z0.large
  by_cases ht : beyond Y p
  · have hf := no_tags hz hp.1 hp.2.1 z0.cover ht
    have he : incomeAt n Y D p = balance n Y p := by
      have hy := z0.high.trans (z0.first.trans z0.second)
      rw [incomeAt,balance,adjust,multi_clean hp.1 (by omega) ht,
        (empty_count hp.1).mpr ht,Nat.cast_zero,sub_zero]
    linarith only [hf,he,hv]
  rcases lt_trichotomy (marked (standard n) p).card 3 with h|h|h
  · have he := small_positive hp.1 hp.2.2.2.1 z0.second (z0.second.trans z0.bound)
      ht (by omega : (marked (standard n) p).card ≤ 2)
    have hg : 0 ≤ incomeAt n Y D p := by
      rw [incomeAt,modelValue,← mul_assoc];exact mul_nonneg he (log_nn _)
    exact add_nonneg (add_nonneg hg hs) hv
  · obtain ⟨r,s,t,h3⟩ := triad_of hp.1 hp.2.2.2.1 h
    linarith only [h3.loss_bound z0 ht hp.2.1,hs]
  exact (hx ⟨h,fifth hp hu ht h⟩).elim

#print axioms steep
#print axioms fifth
#print axioms split_cost

end ZwsAudit.PrimeMark
end
