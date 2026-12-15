import ZwsCheckTwinsTransition

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

structure FitsAt (n i : ℕ) (C : ℝ) (A : Basket) : Prop where
  region : valid A (Cap.primesTo (cut n i))
  empty : ∅ ∈ A
  bound : fits n i A
  loss : ∀ U : Finset ℕ, U ⊆ Ioo 0 n →
    ∑ p ∈ U, lossAt n (cut n i) A p ≤ C * capacityAt n / (2:ℝ)^i

lemma final_basket (hn : 2 ≤ n) (ev : Even n) (hc : 0 ≤ C)
    (ht : cut n (i+1) < 4) :
    FitsAt n i C (Cap.primesTo (cut n i)).powerset := by
  refine ⟨Subset.refl _,mem_powerset.mpr (empty_subset _),terminal_fit (by omega) ht,?_⟩
  intro U _
  have hv := capacity_nonneg hn ev
  have hf : packet (Cap.primesTo (cut n i)).powerset = survival (cut n i) :=
    funext fun p => (full_packet (prime_at _) p).trans (as_clean _ _)
  simp only [lossAt,hf,sub_self,abs_zero,mul_zero,sum_const_zero]
  positivity

lemma add_basket {A : Basket} (hn : 4096 ≤ n) (hl : 1 ≤ log n) (ev : Even n)
    (hc : Controlled C) (hi : 4 ≤ i) (ht : 4 ≤ cut n (i+1)) (ha : FitsAt n (i+1) C A) :
    FitsAt n i C (glued (digit n i) A) := by
  have hh := glue_valid (selected (slice n i) (depthAt i)) ha.region
  rw [slice,together (cut_drop n i)] at hh
  refine ⟨hh,glue_one (unit ..) ha.empty,glued_fit (by omega) ha.region ha.bound,?_⟩
  intro U hu
  let V := U.filter fun p => both n (cut n (i+1)) p ∧ depthAt i < peak n p
  have hv := hc hn hl ev hi ht V (fun _ hp => (mem_filter.mp hp).2.1)
    (fun _ hp => (mem_filter.mp hp).2.2.le)
  have hx (p) (hp : p ∈ U) := point_step (mem_Ioo.mp (hu hp)).1 (mem_Ioo.mp (hu hp)).2
    (cut_drop n i) (depthAt i) ha.region
  refine (sum_le_sum hx).trans ?_
  rw [sum_add_distrib,← sum_filter,← mul_sum]
  refine (add_le_add (ha.loss U hu) (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  rw [pow_succ (2:ℝ) i,pow_add (2:ℝ) i 2]
  ring

#print axioms final_basket
#print axioms add_basket

end ZwsAudit.Twins
end
