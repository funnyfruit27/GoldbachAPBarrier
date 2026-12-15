import ZwsCheckPrimeMarkCofactor
import ZwsCheckPrimeMarkSwitch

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

def spikeOn (n R p : ℕ) : Prop :=
  R^2 ≤ n ∧ R ∣ p ∧ beyond (cut n 6) (p/R)

def spike (n D E p : ℕ) :=
  ∑ t ∈ later (cut n 6) (standard n), ∑ r ∈ links (standard n) D E t,
    ∑ s ∈ links (standard n) D E t, if spikeOn n (r*s*t) p then (1:ℝ) else 0

lemma spike_nn (n D E p : ℕ) : 0 ≤ spike n D E p := by
  refine sum_nonneg fun t _ => sum_nonneg fun r _ => sum_nonneg fun s _ => ?_
  split <;> norm_num

lemma spike_major (ht : t ∈ later (cut n 6) (standard n))
    (hr : r ∈ links (standard n) D E t) (hs : s ∈ links (standard n) D E t)
    (hp : spikeOn n (r*s*t) p) : 1 ≤ spike n D E p := by
  let f := fun t r s => if spikeOn n (r*s*t) p then (1:ℝ) else 0
  have hn (t r s : ℕ) : 0 ≤ f t r s := by unfold f;split <;> norm_num
  let v := fun t r => ∑ s ∈ links (standard n) D E t, f t r s
  have hv (t r : ℕ) : 0 ≤ v t r := sum_nonneg fun _ _ => hn .. 
  let w := fun t => ∑ r ∈ links (standard n) D E t, v t r
  have hw (t : ℕ) : 0 ≤ w t := sum_nonneg fun _ _ => hv ..
  calc
    (1:ℝ) = f t r s := (ite_eq_left hp).symm
    _ ≤ v t r := single_le_sum (f:=f t r) (fun _ _ => hn ..) hs
    _ ≤ w t := single_le_sum (f:=v t) (fun _ _ => hv ..) hr
    _ ≤ _ := single_le_sum (f:=w) (fun _ _ => hw _) ht

def CofactorCap (n i : ℕ) (C : ℝ) :=
    ∀ R : ℕ, 0 < R → beyond (cut n i) R → R^2 ≤ n →
    ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n i) p) →
      (∀ p ∈ U, R ∣ p ∧ beyond (cut n 6) (p/R)) →
      U.card * log n ^ 2 ≤ C * 2^i * capacityAt n / R

theorem spike_volume (hn : 2 ≤ n) (ev : Even n) (hi : 6 ≤ i)
    (hc : 0 < C) (hh : CofactorCap n i C) (hz : cut n i ≤ E)
    (hg : ∀ p ∈ U, Twins.both n (cut n i) p) (D : ℕ) :
    ∑ p ∈ U, spike n D E p * log n ^ 2 ≤
      C * 2^i * capacityAt n * pairSum (standard n) D E (cut n 6) := by
  have hb := capacity_nonneg hn ev
  unfold spike pairSum
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [sum_comm,ridge,sq (∑ r ∈ links (standard n) D E t, (r:ℝ)⁻¹),
    sum_mul,mul_sum,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [sum_comm,mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,sum_const,nsmul_eq_mul]
  by_cases hu : (r*s*t)^2 ≤ n
  · obtain ⟨ha,ht1,_⟩ := in_later.mp ht
    obtain ⟨hr1,hr2,_⟩ := (link_iff ha.pos).mp hr
    obtain ⟨hs1,hs2,_⟩ := (link_iff ha.pos).mp hs
    have hx : beyond (cut n i) (r*s*t) := by
      intro q hq hv
      rcases hq.dvd_mul.mp hv with h|h
      · rcases hq.dvd_mul.mp h with hd|hd
        · rw [(Nat.prime_dvd_prime_iff_eq hq hr1).mp hd];exact hz.trans_lt hr2
        rw [(Nat.prime_dvd_prime_iff_eq hq hs1).mp hd];exact hz.trans_lt hs2
      rw [(Nat.prime_dvd_prime_iff_eq hq ha).mp h]
      exact (cut_dec n hi).trans_lt ht1
    have h1 := hh _ (Nat.mul_pos (Nat.mul_pos hr1.pos hs1.pos) ha.pos) hx hu
      (U.filter (spikeOn n (r*s*t))) (fun _ hp => hg _ (mem_filter.mp hp).1)
      (fun _ hp => (mem_filter.mp hp).2.2)
    refine h1.trans_eq ?_
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv]
    ring
  have he : U.filter (spikeOn n (r*s*t)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hp => hu (mem_filter.mp hp).2.1
  rw [he,card_empty,Nat.cast_zero,zero_mul]
  positivity

#print axioms spike_nn
#print axioms spike_major
#print axioms spike_volume

end ZwsAudit.PrimeMark
end
