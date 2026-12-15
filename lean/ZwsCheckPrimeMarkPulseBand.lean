import ZwsCheckPrimeMarkTiltMain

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

def layer (α : ℝ) (i : ℕ) := α / (2:ℝ)^i
def pulseBand (n : ℕ) (α : ℝ) (i : ℕ) := tiltBand n (layer α i)
def Misses (n : ℕ) (α : ℝ) (m d : ℕ) :=
  ∃ i ∈ range m, ∀ p ∈ pulseBand n α i, ¬p ∣ d

lemma layer_pos (ha : 0 < α) (i : ℕ) : 0 < layer α i := by
  unfold layer
  positivity

lemma layer_next (α : ℝ) (i : ℕ) : layer α (i+1) = layer α i / 2 := by
  rw [layer,layer,pow_succ];ring

lemma layer_anti (ha : 0 < α) : Antitone (layer α) :=
  antitone_nat_of_succ_le fun i => by rw [layer_next]; linarith only [layer_pos ha i]

lemma layer_sum (α : ℝ) (m : ℕ) :
    ∑ i ∈ range m, layer α (i+1) = α - layer α m := by
  induction m with
  | zero => simp [layer]
  | succ m ih =>
    rw [sum_range_succ,ih,layer_next]
    ring

lemma layer_exists (hb : β < α) : ∃ m, β < α - layer α m := by
  have hh := (tendsto_const_nhds (x:=α)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  obtain ⟨m,hm⟩ := (hh.eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
  exact ⟨m,by unfold layer;linarith⟩

lemma pulseBand_sub (hn : 1 ≤ n) (ha : 0 < α) (i : ℕ) :
    pulseBand n α i ⊆ (lawMod n α).primeFactors := by
  have he : layer α i ≤ α := by simpa [layer] using layer_anti ha (Nat.zero_le i)
  rw [lawMod,fact_primes]
  exact sdiff_subset.trans (Nat.primesLE_mono (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n) he)))

lemma pulseBand_before (hn : 1 ≤ n) (ha : 0 < α) (hij : i < j) (hp : p ∈ pulseBand n α i)
    (hq : q ∈ pulseBand n α j) : q < p := by
  have hv : layer α j ≤ layer α i / 2 := by rw [← layer_next];exact layer_anti ha hij
  obtain ⟨_,h1,_⟩ := tiltBand_prime hp
  have h2 := (tiltBand_prime hq).2.2
  have hu : (q:ℝ) ≤ (n:ℝ)^(layer α i / 2) :=
    ((Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hv)
  exact_mod_cast hu.trans_lt h1

lemma pulseBand_unique (hn : 1 ≤ n) (ha : 0 < α) (hp : p ∈ pulseBand n α i)
    (hq : p ∈ pulseBand n α j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (lt_irrefl _ (pulseBand_before hn ha h hp hq))
  · exact h
  exact False.elim (lt_irrefl _ (pulseBand_before hn ha h hq hp))

#print axioms layer_pos
#print axioms layer_next
#print axioms layer_anti
#print axioms layer_sum
#print axioms layer_exists
#print axioms pulseBand_sub
#print axioms pulseBand_before
#print axioms pulseBand_unique

end ZwsAudit.PrimeMark
end
