import ZwsCheckPrimeMarkMixedErase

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

variable {S : Basket}

def packetRule (S : Basket) (d : ℕ) :=
  if d ∈ S.image modulus then Twins.parity d.primeFactors else 0

lemma rule_ok (D : ℕ) (hs : ∅ ∈ S) : unitRule D (packetRule S) := by
  constructor
  · have hh : 1 ∈ S.image modulus := mem_image.mpr ⟨∅,hs,by simp [modulus]⟩
    simp [packetRule,hh,Twins.parity]
  intro i _
  rw [packetRule]
  split <;> simp [Twins.parity]

lemma packet_stencil (hw : ∀ q ∈ W, Nat.Prime q) (hs : valid S W)
    (hh : ∀ V ∈ S, modulus V ≤ D) (p : ℕ) :
    stencil D (packetRule S) p = packet S p := by
  have hp (V : Finset ℕ) (hv : V ∈ S) : ∀ q ∈ V, Nat.Prime q :=
    fun q hq => hw q (hs.sub hv hq)
  have hi : Set.InjOn modulus S := fun _ h1 _ h2 h =>
    mod_inj (hp _ h1) (hp _ h2) h
  have ht : S.image modulus ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨mod_pos (hp V hv),hh V hv⟩
  rw [stencil,← sum_subset ht (f:=fun d => packetRule S d * divides d p)
      (fun d _ hd => by simp [packetRule,hd]),sum_image hi,packet]
  refine sum_congr rfl fun V hv => ?_
  have ha : modulus V ∈ S.image modulus := mem_image_of_mem _ hv
  rw [packetRule,ite_eq_left ha,show (modulus V).primeFactors = V from
    Nat.primeFactors_prod (hp V hv)]

def partialSign (U : Finset ℕ) (j : ℕ) : ℝ := ∑ V ∈ retain U j, Twins.parity V

lemma partial_empty (j : ℕ) : partialSign ∅ j = 1 := by
  simp [partialSign,retain,Twins.parity,sum_filter]

lemma retained_sign (hw : ∀ q ∈ W, Nat.Prime q) (j p : ℕ) :
    packet (retain W j) p = partialSign (Twins.hits W p) j := by
  rw [packet_sum hw (selected ..),partialSign]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext V
  simp only [retain,mem_filter,mem_powerset]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (filter_subset ..),h.2⟩,h.1⟩⟩

lemma sign_insert (hq : q ∉ U) (j : ℕ) :
    partialSign (insert q U) j = (-1:ℝ)^j * (U.card.choose j) := by
  rw [partialSign,retain,sum_filter,sum_powerset_insert hq,← sum_add_distrib]
  have hh : U.powerset.filter (fun V => V.card = j) = powersetCard j U := by
    ext V
    simp [mem_powersetCard]
  calc
    _ = ∑ V ∈ U.powerset, if V.card = j then (-1:ℝ)^j else 0 := by
      refine sum_congr rfl fun V hv => ?_
      have hu : q ∉ V := fun hx => hq (mem_powerset.mp hv hx)
      simp only [Twins.parity,card_insert_of_notMem hu,pow_succ]
      rcases lt_trichotomy V.card j with h|h|h
      · rw [ite_eq_left h.le,ite_eq_left (show V.card+1 ≤ j from h),ite_eq_right h.ne]
        ring
      · simp [h]
      · simp [h.not_ge,h.ne',show ¬ V.card+1 ≤ j by omega]
    _ = _ := by rw [← sum_filter,hh,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]

#print axioms rule_ok
#print axioms packet_stencil
#print axioms partial_empty
#print axioms retained_sign
#print axioms sign_insert

end ZwsAudit.PrimeMark
end
