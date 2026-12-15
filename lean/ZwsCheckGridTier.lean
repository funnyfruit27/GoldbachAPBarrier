import ZwsCheckGridBatch

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g z : Fin k → ℕ} {D₀ : ℝ}


theorem one_rank (st : State n j D₀ ε t δ c) (hs : ∀ m ∈ S, High n j m)
    (hD : ∀ m ∈ S, spaced n j D₀ m) (hc : controls n D₀ S w F) (hk : S ⊆ pile n k) :
    (∑ m ∈ S, w m * pay n m) ≤ (∑ m ∈ pile n k, F m) * factor n ε c +
      (n:ℝ)^(1/(4*(j:ℝ))) * (n:ℝ)^(1-δ) := by
  have he := pack_estimate st hs hD hc k
  have h1 : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 := square_pile hk (fun m hm => (hs _ hm).2.2.1) (fun m => w m * pay n m)
  rw [← mul_le_mul_iff_right₀ (zero_lt_one.trans_le h1),← h2,mul_add,← mul_assoc]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right (upper_pile hc.2.1 n k) st.nn)
    (le_mul_of_one_le_left (by positivity) h1))

theorem restrict (hc : controls n D₀ S w F) (ht : T ⊆ S) : controls n D₀ T w F :=
  ⟨fun m hm => hc.1 m (ht hm),hc.2.1,fun m hm => hc.2.2 m (ht hm)⟩

def lengths (n : ℕ) := range (⌊2*Real.log n⌋₊+1)

theorem lengths_mem (hm : 0 < m) (hn : m ≤ n) : rank m ∈ lengths n :=
  mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (rank_bound hm hn)))

theorem all_ranks (st : State n j D₀ ε t δ c) (hs : ∀ m ∈ S, High n j m)
    (hD : ∀ m ∈ S, spaced n j D₀ m) (hc : controls n D₀ S w F) :
    (∑ m ∈ S, w m * pay n m) ≤ (∑ m ∈ Icc 1 n, F m) * factor n ε c +
      (lengths n).card * ((n:ℝ)^(1/(4*(j:ℝ))) * (n:ℝ)^(1-δ)) := by
  have hx (m : ℕ) (hm : m ∈ S) : m ∈ Icc 1 n := by
    have hh := hs m hm
    exact mem_Icc.mpr ⟨hh.1,by have := hh.2.1;omega⟩
  have hf (k : ℕ) : S.filter (fun m => rank m = k) ⊆ pile n k := by
    intro m hm
    exact mem_filter.mpr ⟨hx _ (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  have h1 := sum_le_sum (s:=lengths n) (fun k _ => one_rank st
    (fun m h => hs m (mem_filter.mp h).1) (fun m h => hD m (mem_filter.mp h).1)
    (restrict hc (filter_subset _ _)) (hf k))
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul] at h1
  unfold pile at h1
  rw [← sum_fiberwise_of_maps_to (t:=lengths n) (s:=S)
    (fun m hm => lengths_mem (mem_Icc.mp (hx m hm)).1 (mem_Icc.mp (hx m hm)).2) (fun m => w m * pay n m),
    ← sum_fiberwise_of_maps_to (s:=Icc 1 n) (t:=lengths n)
    (fun _ hm => lengths_mem (mem_Icc.mp hm).1 (mem_Icc.mp hm).2) F]
  exact h1

#print axioms one_rank
#print axioms all_ranks

end ZwsAudit.Grid
end
