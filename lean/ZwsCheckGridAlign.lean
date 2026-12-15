import ZwsCheckGridExcess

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


theorem slot_mono (hd : 0 < D₀) : Monotone (slot D₀) := by
  intro p q h
  refine Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left ?_ hd.le)
  by_cases he : p = 0
  · simp only [he,Nat.cast_zero,Real.log_zero]
    exact Real.log_natCast_nonneg _
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero he) (Nat.cast_le.mpr h)

theorem ordered (hd : 0 < D₀) (n : ℕ) : (hist D₀ n).Pairwise (· ≤ ·) :=
  List.pairwise_map.mpr ((Nat.primeFactorsList_sorted n).pairwise.imp fun h => slot_mono hd h)

theorem canonical (hm : 0 < m) (hk : rank m = k) :
    ∃ f : Fin k → ℕ, List.ofFn f = m.primeFactorsList ∧ allPrime f ∧ Box.val f = m := by
  have hl : ∃ f : Fin k → ℕ, List.ofFn f = m.primeFactorsList :=
    ⟨_,(List.ofFn_congr hk m.primeFactorsList.get).symm.trans (List.ofFn_get _)⟩
  obtain ⟨f,hf⟩ := hl
  refine ⟨f,hf,fun i => ?_,?_⟩
  · exact Nat.prime_of_mem_primeFactorsList (by rw [← hf];exact List.mem_ofFn.mpr ⟨i,rfl⟩)
  rw [Box.val,← List.prod_ofFn,hf,Nat.prod_primeFactorsList hm.ne']

theorem aligned (hd : 0 < D₀) (hm : 0 < m) (hr : 0 < r)
    (he : (hist D₀ m).Perm (hist D₀ r)) :
    ∃ f g : Fin (rank m) → ℕ, allPrime f ∧ allPrime g ∧ Box.val f = m ∧ Box.val g = r ∧
      key D₀ f = key D₀ g := by
  have hk : rank r = rank m := by simpa only [rank,hist,List.length_map] using he.length_eq.symm
  obtain ⟨f,hf,hp,h1⟩ := canonical hm (k:=rank m) rfl
  obtain ⟨g,hg,hq,h2⟩ := canonical hr hk
  have hh := he.eq_of_pairwise' (ordered hd m) (ordered hd r)
  unfold hist at hh
  rw [← hf,← hg,List.map_ofFn,List.map_ofFn] at hh
  exact ⟨f,g,hp,hq,h1,h2,List.ofFn_injective hh⟩

theorem product_le (hd : 0 < D₀) (hm : 0 < m) (hr : 0 < r)
    (he : (hist D₀ m).Perm (hist D₀ r)) :
    (r:ℝ) ≤ Real.exp ((rank m:ℝ)/D₀)*m := by
  obtain ⟨f,g,hp,hq,h1,h2,h3⟩ := aligned hd hm hr he
  have hv : g ∈ cell D₀ (key D₀ f) := (cell_iff hd).mpr ⟨hq,h3.symm⟩
  have hle : Box.val g ≤ Box.val (hi D₀ (key D₀ f)) :=
    Finset.prod_le_prod (fun i _ => (in_tuples.mp hv i).2.1)
  rw [← h1,← h2]
  rw [rank_val hp]
  exact (Nat.cast_le.mpr hle).trans (growth hd hp)

#print axioms aligned
#print axioms product_le

end ZwsAudit.Grid
end
