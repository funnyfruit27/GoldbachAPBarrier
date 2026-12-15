import ZwsCheckTwinsWitness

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

variable {A B : Basket}

lemma glue_valid (ha : valid A U) (hb : valid B V) : valid (glued A B) (U ∪ V) := by
  intro R hR
  obtain ⟨⟨S,T⟩,h,rfl⟩ := mem_image.mp hR
  obtain ⟨hs,ht⟩ := mem_product.mp h
  exact mem_powerset.mpr (union_subset_union (ha.sub hs) (hb.sub ht))

lemma glue_one (ha : ∅ ∈ A) (hb : ∅ ∈ B) : ∅ ∈ glued A B :=
  mem_image.mpr ⟨(∅,∅),mem_product.mpr ⟨ha,hb⟩,empty_union _⟩

lemma glue_extract {S T : Finset ℕ} (hd : Disjoint U V) (hs : S ⊆ U) (ht : T ⊆ V) :
    (S ∪ T) ∩ U = S := by
  ext q
  simp only [mem_inter,mem_union]
  exact ⟨fun h => h.1.resolve_right (fun hx => disjoint_left.mp hd h.2 (ht hx)),
    fun h => ⟨Or.inl h,hs h⟩⟩

theorem glue_inj (ha : valid A U) (hb : valid B V) (hd : Disjoint U V) :
    Set.InjOn (fun T : Finset ℕ × Finset ℕ => T.1 ∪ T.2) (A ×ˢ B) := by
  rintro ⟨S,T⟩ h ⟨S',T'⟩ h' he
  obtain ⟨hs,ht⟩ := mem_product.mp h
  obtain ⟨hs',ht'⟩ := mem_product.mp h'
  change S ∪ T = S' ∪ T' at he
  apply Prod.ext
  · exact (glue_extract hd (ha.sub hs) (hb.sub ht)).symm.trans
      ((congrArg (· ∩ U) he).trans (glue_extract hd (ha.sub hs') (hb.sub ht')))
  rw [union_comm S T,union_comm S' T'] at he
  exact (glue_extract hd.symm (hb.sub ht) (ha.sub hs)).symm.trans
    ((congrArg (· ∩ V) he).trans (glue_extract hd.symm (hb.sub ht') (ha.sub hs')))

theorem packet_glued (ha : valid A U) (hb : valid B V) (hd : Disjoint U V)
    (hu : ∀ q ∈ U, Nat.Prime q) (hv : ∀ q ∈ V, Nat.Prime q) (p : ℕ) :
    packet (glued A B) p = packet A p * packet B p := by
  rw [packet,glued,sum_image (glue_inj ha hb hd),sum_product,packet,packet,sum_mul]
  refine sum_congr rfl fun S hs => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have he : Disjoint S T := hd.mono (ha.sub hs) (hb.sub ht)
  have hS : ∀ q ∈ S, Nat.Prime q := fun q h => hu q (ha.sub hs h)
  have hT : ∀ q ∈ T, Nat.Prime q := fun q h => hv q (hb.sub ht h)
  have hU : ∀ q ∈ S ∪ T, Nat.Prime q :=
    fun q h => (mem_union.mp h).elim (hS q) (hT q)
  have hh : modulus (S ∪ T) ∣ p ↔ modulus S ∣ p ∧ modulus T ∣ p := by
    rw [mod_dvd hU,mod_dvd hS,mod_dvd hT]
    simp only [mem_union,or_imp,forall_and]
  dsimp
  simp only [parity,card_union_of_disjoint he,pow_add,divides,hh]
  by_cases hx : modulus S ∣ p <;> by_cases hy : modulus T ∣ p <;> simp [hx,hy]

#print axioms glue_valid
#print axioms glue_inj
#print axioms packet_glued

end ZwsAudit.Twins
end
