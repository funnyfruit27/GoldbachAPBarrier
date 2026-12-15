import ZwsCheckPrimeMarkPulseBand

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

theorem pulseBand_miss (hn : 2 ≤ n) (ha : 0 < α) (hb : β < α - layer α m)
    (hd : 1 ≤ d) (ht : d ≤ powerAt n β) : Misses n α m d := by
  by_contra hh
  unfold Misses at hh
  push Not at hh
  choose! f hf hf' using hh
  have hsub : (range m).image f ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(tiltBand_prime (hf i hi)).1,hf' i hi,by omega⟩
  have hinj : Set.InjOn f ↑(range m) := by
    intro i hi j hj he
    have h0 := hf i hi
    rw [he] at h0
    exact pulseBand_unique (by omega) ha h0 (hf j hj)
  have hx := Sieve.log_dvd hd hsub
  rw [sum_image hinj] at hx
  have hs : (α-layer α m)*log n ≤ log d := by
    rw [← layer_sum,sum_mul]
    refine (sum_le_sum ?_).trans hx
    intro i hi
    have hu := (tiltBand_prime (hf i hi)).2.1
    have hv := Real.log_le_log (by positivity : 0 < (n:ℝ)^(layer α i/2)) hu.le
    rwa [Real.log_rpow (by positivity),← layer_next] at hv
  have hv : (d:ℝ) ≤ (n:ℝ)^β := (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  have hz := Real.log_le_log (by positivity) hv
  rw [Real.log_rpow (by positivity)] at hz
  exact (mul_lt_mul_of_pos_right hb (Real.log_pos (by exact_mod_cast (by omega : 1 < n) :
    (1:ℝ)<n))).not_ge (hs.trans hz)

#print axioms pulseBand_miss

end ZwsAudit.PrimeMark
end
