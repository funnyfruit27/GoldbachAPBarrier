import ZwsCheckHingeSmall
import ZwsCheckHingePointwise

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Rise
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Hinge
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

theorem wave_lip (l : List ℝ) (u : ℝ) (ht : 0 ≤ t) :
    |Wave.diff Wave.ramp l u - Wave.diff Wave.ramp l (u-t)| ≤ (2:ℝ)^l.length * t := by
  induction l generalizing u with
  | nil =>
    simp only [Wave.diff,Wave.ramp,List.length_nil,pow_zero,one_mul]
    rw [abs_le]
    rcases le_total 0 (u-t) with h|h
    · rw [max_eq_left h,max_eq_left (by linarith : 0 ≤ u)]
      constructor <;> linarith
    · rw [max_eq_right h,sub_zero]
      exact ⟨(neg_nonpos.mpr ht).trans (le_max_right _ _),max_le (by linarith) ht⟩
  | cons v l ih =>
    have h1 := abs_le.mp (ih u)
    have h2 := abs_le.mp (ih (u-v))
    rw [Wave.diff,Wave.diff,show u-t-v = u-v-t by ring,List.length_cons,pow_succ,abs_le]
    constructor <;> linarith only [h1,h2]

theorem length_eq (n m : ℕ) :
    (lengths n m).length = m.primeFactors.card := by
  rw [lengths,List.length_map,← List.toFinset_card_of_nodup (List.nodup_dedup _),
    List.toFinset_dedup,Nat.toFinset_factors]

theorem wave_mark (hm : 1 < m) (n : ℕ) (x : ℝ) :
    mark n (Hinge.ramp x) m = Wave.diff Wave.ramp (lengths n m) x := by
  rw [diff_moebius _ _ (by omega : m ≠ 0)]
  refine sum_congr rfl fun d _ => ?_
  rw [Hinge.ramp,max_comm]
  rfl

theorem min_entry (hm : 1 < m) (n : ℕ) : len n m.minFac ∈ lengths n m := by
  apply List.mem_map_of_mem
  rw [List.mem_dedup,← List.mem_toFinset,Nat.toFinset_factors]
  exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _,by omega⟩

def limitWeight (n m : ℕ) (x : ℝ) := min x (len n m.minFac)

theorem mark_min (hm : 1 < m) (n : ℕ) (hx : 0 ≤ x) :
    |mark n (Hinge.ramp x) m| ≤ (2:ℝ)^m.primeFactors.card * limitWeight n m x := by
  rw [wave_mark hm,← length_eq n m,limitWeight]
  rcases le_total x (len n m.minFac) with h|h
  · rw [min_eq_left h]
    have h1 := wave_lip (lengths n m) x hx
    rw [sub_self,diff_of_nonpos Wave.ramp (fun _ h => ramp_neg h) lengths_nonneg le_rfl,
      sub_zero] at h1
    exact h1
  rw [min_eq_right h]
  have h2 := List.perm_cons_erase (min_entry hm n)
  rw [diff_perm _ h2, Wave.diff]
  exact (wave_lip _ _ (len_nonneg _ _)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (List.erase_sublist ..).length_le) (len_nonneg _ _))

#print axioms wave_lip
#print axioms length_eq
#print axioms mark_min

end ZwsAudit.Rise
end
