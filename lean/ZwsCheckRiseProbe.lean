import ZwsCheckRiseUniform
import ZwsCheckRiseLift

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Rise
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Hinge
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

open ZwsAudit.Cap AlpogeAquilaSmoothTail

def probe (n : ℕ) (t : ℝ) (p : ℕ) := if Cap.level n t < p then (1:ℝ)/2 else 0

theorem probe_nn (n : ℕ) (t : ℝ) (p : ℕ) : 0 ≤ probe n t p := by
  unfold probe
  split <;> norm_num

theorem probe_max (n : ℕ) (t : ℝ) (p : ℕ) : probe n t p ≤ 11/5 := by
  unfold probe
  split <;> norm_num

theorem expo_eq (hn : 1 ≤ n) (ht : t ≤ 1) :
    (∑ p ∈ (Icc 1 n).filter Nat.Prime, probe n t p / (p:ℝ)) =
      (reciprocal n - reciprocal (Cap.level n t))/2 := by
  have hz : Cap.level n t ≤ n := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn : (1:ℝ) ≤ n) ht)
  have hp : (Icc 1 n).filter Nat.Prime = primesTo n := by
    ext p
    simp only [mem_filter,mem_Icc,primesTo]
    exact ⟨fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2⟩, fun h => ⟨⟨h.2.pos,h.1.2⟩,h.2⟩⟩
  have hu : primesTo (Cap.level n t) ⊆ primesTo n :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl hz)
  have h1 : primesTo n \ primesTo (Cap.level n t) =
      (primesTo n).filter fun p => Cap.level n t < p := by
    ext p
    simp only [Finset.mem_sdiff,primesTo,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨⟨h2,hp⟩,hr⟩,h⟩
      exact ⟨⟨⟨h2,hp⟩,hr⟩,lt_of_not_ge fun hq => h ⟨⟨h2,hq⟩,hr⟩⟩
    exact fun h => ⟨h.1,fun hh => h.2.not_ge hh.1.2⟩
  rw [hp,reciprocal,reciprocal,← sum_sdiff_eq_sub hu,h1,sum_div,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold probe
  split <;> ring

theorem expo_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ t : ℝ, 0 < t → t ≤ 1 →
      Real.exp (∑ p ∈ (Icc 1 n).filter Nat.Prime, probe n t p / (p:ℝ)) * Real.sqrt t ≤ C := by
  obtain ⟨K,hK⟩ := reciprocal_cost
  refine ⟨Real.exp (K/2),by positivity,fun n hn t ht hu => ?_⟩
  rw [expo_eq (by omega) hu,← Real.exp_log (Real.sqrt_pos.2 ht),← Real.exp_add,
    Real.exp_le_exp,Real.log_sqrt ht.le]
  linarith only [hK n hn t ht]

theorem probe_exact (ht : t < len n m.minFac) (hl : 0 < Real.log n) :
    radProd (probe n t) m = ((1:ℝ)/2)^m.primeFactors.card := by
  have hn : 0 < (n:ℝ) := by
    by_contra! hn
    have : (n:ℝ) = 0 := le_antisymm hn (by positivity)
    rw [this,Real.log_zero] at hl
    exact lt_irrefl _ hl
  have hf (p : ℕ) (hp : p ∈ m.primeFactors) : probe n t p = 1/2 := by
    rw [probe,ite_eq_left]
    have h1 := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
      (Nat.dvd_of_mem_primeFactors hp)
    have h0 : 0 < (m.minFac:ℝ) := by exact_mod_cast Nat.minFac_pos m
    have hu := (lt_div_iff₀ hl).mp ht
    rw [← Real.log_rpow hn] at hu
    exact lt_of_lt_of_le ((Nat.floor_lt (by positivity)).mpr
      ((Real.log_lt_log_iff (by positivity) h0).mp hu)) h1
  rw [radProd,prod_congr rfl hf,prod_const]

#print axioms expo_upper
#print axioms probe_exact

end ZwsAudit.Rise
end
