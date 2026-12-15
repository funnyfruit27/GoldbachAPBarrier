import ZwsCheckTwinsPacket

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

def witness (W : Finset ℕ) (p : ℕ) : ℝ := if hits W p = ∅ then 1 else 0

lemma witness_size (W : Finset ℕ) (p : ℕ) : |witness W p| ≤ (2:ℝ)^(hits W p).card := by
  refine le_trans ?_ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  unfold witness
  split <;> norm_num

lemma full_packet (hw : ∀ q ∈ W, Nat.Prime q) (p : ℕ) :
    packet W.powerset p = witness W p := by
  have he : W.powerset.filter (fun V => V ⊆ hits W p) = (hits W p).powerset := by
    ext
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans (filter_subset _ _), h⟩⟩
  rw [packet_sum hw (show valid W.powerset W from Subset.refl _),he]
  have hh := prod_one_add (f:=fun _ : ℕ => (-1:ℝ)) (hits W p)
  simp only [prod_const] at hh
  unfold parity
  rw [← hh,witness]
  by_cases h : hits W p = ∅
  · simp [h]
  have hc : (hits W p).card ≠ 0 := by simpa using h
  simp [h,hc]

theorem retain_exact (hw : ∀ q ∈ W, Nat.Prime q) (hp : (hits W p).card ≤ s) :
    packet (retain W s) p = witness W p := by
  rw [← full_packet hw p,packet_sum hw (selected W s),packet_sum hw (show valid W.powerset W from Subset.refl _)]
  refine sum_congr ?_ fun _ _ => rfl
  ext V
  simp only [retain,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(card_le_card h.2).trans hp⟩,h.2⟩⟩

lemma pass_iff (z p : ℕ) : hits (Cap.primesTo z) p = ∅ ↔ beyond z p := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h r hr hd
    by_contra! hx
    exact h r (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le,hx⟩,hr⟩,hd⟩)
  intro h r hr
  obtain ⟨hh,hd⟩ := mem_filter.mp hr
  obtain ⟨hu,hv⟩ := mem_filter.mp hh
  exact (h r hv hd).not_ge (mem_Icc.mp hu).2

#print axioms full_packet
#print axioms retain_exact
#print axioms pass_iff

end ZwsAudit.Twins
end
