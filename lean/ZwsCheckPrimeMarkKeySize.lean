import ZwsCheckPrimeMarkMainKey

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

lemma fewest_all (hc : U.card ≤ h) : fewest h U = U := by
  refine filter_true_of_mem fun q hq => ?_
  have ht : U.filter (· < q) ⊂ U :=
    ⟨filter_subset _ _,fun he => (lt_irrefl q) (mem_filter.mp (he hq)).2⟩
  exact (card_lt_card ht).trans_le hc

lemma fewest_len (h : ℕ) (U : Finset ℕ) : (fewest h U).card = min h U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ht : U.card ≤ h
    · rw [fewest_all ht,min_eq_right ht]
    have he : U.Nonempty := card_pos.mp (by omega)
    let r := U.max' he
    have hr : r ∈ U := max'_mem ..
    have hs : ∀ p ∈ U.erase r, p < r := fun p hp =>
      lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hp).2) (mem_erase.mp hp).1
    have hx : h ≤ (U.erase r).card := by rw [card_erase_of_mem hr];omega
    have hg := fewest_stop hs hx
    rw [insert_erase hr] at hg
    rw [hg,ih _ (erase_ssubset hr),min_eq_left hx,min_eq_left (lt_of_not_ge ht).le]

lemma menu_empty (hp : 0 < p) (hh : 0 < h) :
    menu Y h p = ∅ ↔ beyond Y p := by
  have hc : menu Y h p = ∅ ↔ marked Y p = ∅ := by
    rw [← card_eq_zero,menu,fewest_len,← card_eq_zero]
    omega
  rw [hc]
  constructor
  · intro he q hq hd
    by_contra! hl
    have hx := (small_mem hp).mpr (show Nat.Prime q ∧ q ∣ p ∧ q ≤ Y from ⟨hq,hd,hl⟩)
    rw [he] at hx
    exact notMem_empty q hx
  intro hb
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨ha,hd,ht⟩ := (small_mem hp).mp hq
  exact (hb q ha hd).not_ge ht

lemma empty_iff (hp : p ∈ bin n l j) (hh : 0 < h) (hk : 0 < k) :
    basket n l p h k = silent ↔ beyond (baseCut n l) p ∧ beyond (baseCut n l) (n-p) := by
  have hx : node n (primaryLevel l) p := node_at (full n) hp false
  have hy : node n (primaryLevel l) (n-p) := node_at (full n) hp true
  rw [basket,silent,Prod.mk.injEq,menu_empty hx.1 hh,menu_empty hy.1 hk]

#print axioms fewest_all
#print axioms fewest_len
#print axioms menu_empty
#print axioms empty_iff

end ZwsAudit.PrimeMark
end
