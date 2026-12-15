import ZwsCheckPositiveLocalize

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def blockIndex (r : ℕ) := Nat.log 2 (r-1)
def indices (n : ℕ) := range (Nat.log 2 n + 1)
def occupants (S : Finset ℕ) (j : ℕ) := S.filter (fun r => blockIndex r = j)
def rich (n : ℕ) (S : Finset ℕ) := (indices n).filter fun j =>
  1/100000000000 < Real.log n * harm (occupants S j)

variable {S : Finset ℕ}

theorem into_band (h : S ⊆ slopes n) (j : ℕ) :
    occupants S j ⊆ band (2^j) := by
  intro r hr
  obtain ⟨hr',he⟩ := mem_filter.mp hr
  have hr1 := (slope_info (h hr')).1
  have h1 := Nat.pow_log_le_self 2 (by omega : r-1 ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r-1)
  rw [pow_succ,mul_comm] at h2
  rw [← he,blockIndex]
  exact mem_Ioc.mpr (by omega)

theorem index_mem (hr : r ∈ slopes n) : blockIndex r ∈ indices n := by
  have hx := (slope_info hr).2.1.trans (Nat.div_le_self n (long n))
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.sub_le r 1).trans hx)))

theorem partition_harm (h : S ⊆ slopes n) :
    ∑ j ∈ indices n, harm (occupants S j) = harm S :=
  sum_fiberwise_of_maps_to (fun _ hr => index_mem (h hr)) (fun r => (r:ℝ)⁻¹)

theorem index_bound (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) :
    ((indices n).card:ℝ) ≤ 3*Real.log n := by
  have ht : (2:ℝ)^(Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hx := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at hx
  rw [indices,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [hx,hl,mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]

theorem mass_budget :
    ∀ᶠ n : ℕ in atTop, ∀ S ⊆ slopes n,
      Real.log n * harm S ≤ 530000 * (rich n S).card + 3 * Real.log n / 100000000000 := by
  filter_upwards [band_harm,eventually_ge_atTop 1,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hh hn hl
  intro S hS
  have he : Real.log n * harm S ≤
      ∑ j ∈ indices n,
        ((if 1/100000000000 < Real.log n * harm (occupants S j) then (530000:ℝ) else 0)
          + 1/100000000000) := by
    rw [← partition_harm hS,mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h := hh (2^j) (one_le_pow₀ (by decide : 1 ≤ 2)) (occupants S j)
      ((filter_subset _ _).trans hS) (into_band hS j)
    split <;> linarith
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  unfold rich
  linarith only [he,index_bound hn hl]

#print axioms into_band
#print axioms partition_harm
#print axioms mass_budget

end ZwsAudit.Positive
end
