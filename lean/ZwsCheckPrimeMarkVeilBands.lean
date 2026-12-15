import ZwsCheckPrimeMarkGuardMain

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

def ringLayer (α θ : ℝ) (i : ℕ) := α * θ^i
def ringBand (n : ℕ) (α θ : ℝ) (i : ℕ) :=
  Nat.primesLE (powerAt n (ringLayer α θ i)) \
    Nat.primesLE (powerAt n (ringLayer α θ (i+1)))
def ShelfTest (n : ℕ) (α θ : ℝ) (m d : ℕ) :=
  ∃ i ∈ range m, ∀ p ∈ ringBand n α θ i, ¬ p ∣ d

lemma ringLayer_pos (ha : 0 < α) (ht : 0 < θ) (i : ℕ) :
    0 < ringLayer α θ i := mul_pos ha (pow_pos ht i)
lemma ringLayer_next (α θ : ℝ) (i : ℕ) :
    ringLayer α θ (i+1) = ringLayer α θ i * θ := by
  rw [ringLayer,ringLayer,pow_succ,mul_assoc]
lemma ringLayer_anti (ha : 0 < α) (ht : 0 < θ) (hv : θ < 1) :
    Antitone (ringLayer α θ) :=
  antitone_nat_of_succ_le fun i => by
    rw [ringLayer_next]
    exact mul_le_of_le_one_right (ringLayer_pos ha ht i).le hv.le

lemma ringBand_prime (hp : p ∈ ringBand n α θ i) :
    p.Prime ∧ (n:ℝ)^(ringLayer α θ (i+1)) < p ∧ p ≤ powerAt n (ringLayer α θ i) := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨he,hh⟩ := Nat.mem_primesLE.mp h1
  have hv : powerAt n (ringLayer α θ (i+1)) < p :=
    lt_of_not_ge (fun h => h2 (Nat.mem_primesLE.mpr ⟨h,hh⟩))
  exact ⟨hh,(Nat.floor_lt (by positivity)).mp hv,he⟩

lemma ringBand_sub (hn : 1 ≤ n) (ha : 0 < α) (ht : 0 < θ) (hv : θ < 1) (i : ℕ) :
    ringBand n α θ i ⊆ (lawMod n α).primeFactors := by
  have he : ringLayer α θ i ≤ α := by simpa [ringLayer] using ringLayer_anti ha ht hv (Nat.zero_le i)
  rw [lawMod,fact_primes]
  exact sdiff_subset.trans (Nat.primesLE_mono (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n) he)))

lemma ringBand_before (hn : 1 ≤ n) (ha : 0 < α) (ht : 0 < θ) (hv : θ < 1) (hij : i < j)
    (hp : p ∈ ringBand n α θ i) (hq : q ∈ ringBand n α θ j) : q < p := by
  have he : ringLayer α θ j ≤ ringLayer α θ (i+1) := ringLayer_anti ha ht hv hij
  obtain ⟨_,h1,_⟩ := ringBand_prime hp
  have h2 := (ringBand_prime hq).2.2
  have hu : (q:ℝ) ≤ (n:ℝ)^(ringLayer α θ (i+1)) :=
    ((Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) he)
  exact_mod_cast hu.trans_lt h1

lemma ringBand_unique (hn : 1 ≤ n) (ha : 0 < α) (ht : 0 < θ) (hv : θ < 1)
    (hp : p ∈ ringBand n α θ i) (hq : p ∈ ringBand n α θ j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (lt_irrefl _ (ringBand_before hn ha ht hv h hp hq))
  · exact h
  exact False.elim (lt_irrefl _ (ringBand_before hn ha ht hv h hq hp))

#print axioms ringLayer_pos
#print axioms ringLayer_next
#print axioms ringLayer_anti
#print axioms ringBand_prime
#print axioms ringBand_sub
#print axioms ringBand_before
#print axioms ringBand_unique

end ZwsAudit.PrimeMark
end
