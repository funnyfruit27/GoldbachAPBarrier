import ZwsCheckDivisorWeight

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Divisor
open AquilaSpline AquilaSpline.Fit AquilaSpline.SourceSpline
open Real ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Hinge ZwsAudit.Moment
open Finset
variable {k m n i j : ℕ} {δ α β ε c C t R a b x y u v : ℝ} {p h f q g : ℝ → ℝ}

/-- The original prime row, without a restriction on N-p. -/
def bandPrimes (n : ℕ) := samples (n/2) (5*n/8)
def signedWeight (n p : ℕ) := logWeight p * mob (n-p)
def A (n d : ℕ) := AP n (bandPrimes n) (signedWeight n) d
def H (n : ℕ) := ⌊(n:ℝ)^level⌋₊
def B₀ (n : ℕ) (r : ℕ → ℝ) :=
  log n * ∑ d ∈ Finset.Icc 1 (H n), (mob d * r d) * wt (coordinate n d)

lemma mark_cut (hl : 0 < log n) (hm : 0 < m) :
    mark n wt m =
      ∑ d ∈ (cutoff n level).filter (fun d => d ∣ m), mob d * wt (coordinate n d) := by
  have hf : (cutoff n level).filter (fun d => d ∣ m) ⊆ m.divisors := by
    exact fun d hd => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hm.ne'⟩
  unfold mark
  refine (Finset.sum_subset hf ?_).symm
  intro d hd he
  have h1 := Nat.pos_of_mem_divisors hd
  have hh : level ≤ coordinate n d := le_of_not_ge fun h => he
    (Finset.mem_filter.mpr ⟨(in_range hl h1).mpr h,(Nat.mem_divisors.mp hd).1⟩)
  rw [support_bound hh,mul_zero]

theorem row_identity (hw : Window n (n/2) (5*n/8)) :
    signedRow n = B₀ n (A n) := by
  have hl : 0 < log n := by linarith only [hw.high]
  change log n * (∑ p ∈ bandPrimes n, logWeight p * (mob (n-p) * mark n wt (n-p))) =
    log n * ∑ d ∈ cutoff n level, (mob d * A n d) * wt (coordinate n d)
  congr 1
  simp_rw [A,AP,Finset.mul_sum,Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm (s:=cutoff n level)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mark_cut hl (gap_pos hw hp),Finset.sum_filter,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold signedWeight
  split <;> ring

theorem inactive {d : ℕ} (hw : Window n (n/2) (5*n/8))
    (hd : d ∈ Finset.Icc 1 (H n)) (h : ¬(Squarefree d ∧ n.Coprime d)) :
    mob d * A n d = 0 := by
  by_cases hs : Squarefree d
  · have ha : d ≤ n/2 := by
      exact_mod_cast (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hd).2
        |>.trans (root_range hw (by norm_num [level] : level ≤ 1/2))
    rw [A,bandPrimes,noncoprime hw ha (fun hc => h ⟨hs,hc⟩) (Finset.mem_Icc.mp hd).1,mul_zero]
  simp [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

#print axioms mark_cut
#print axioms row_identity
#print axioms inactive

end ZwsAudit.Divisor
end
