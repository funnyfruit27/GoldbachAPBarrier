import ZwsCheckGridDrift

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

variable {X₀ : ℝ}

theorem border_inside (h : Regular n D₀ X₀) (hm : m ∈ zone n a b X₀)
    (hr : r ∈ Icc 1 n) (hh : (hist D₀ m).Perm (hist D₀ r))
    (hg : r ∉ defects n a b D₀ X₀) : r ∈ Icc a b := by
  have ha := mem_Icc.mp (mem_filter.mp hm).1
  have hu : r ∉ bandSet n a (spread n D₀) :=
    fun i => hg (mem_union_left _ (mem_union_left _ i))
  have hv : r ∉ bandSet n b (spread n D₀) :=
    fun i => hg (mem_union_left _ (mem_union_right _ i))
  have hx := abs_le.mp (near_val h.large h.fine (held hm) hr hh)
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr ha.1
  have h2 := Nat.cast_le (α:=ℝ) |>.mpr ha.2
  apply mem_Icc.mpr
  constructor
  · by_contra! hj
    have := Nat.cast_lt (α:=ℝ) |>.mpr hj
    exact hu (mem_filter.mpr ⟨hr,abs_le.mpr (by constructor <;> linarith)⟩)
  by_contra! hj
  have := Nat.cast_lt (α:=ℝ) |>.mpr hj
  exact hv (mem_filter.mpr ⟨hr,abs_le.mpr (by constructor <;> linarith)⟩)

theorem inside_zone (h : Regular n D₀ X₀) (hb : 2*b < n) (hm : m ∈ zone n a b X₀)
    (hr : r ∈ Icc 1 n) (hh : (hist D₀ m).Perm (hist D₀ r))
    (hg : r ∉ defects n a b D₀ X₀) : r ∈ zone n a b X₀ := by
  have hc := border_inside h hm hr hh hg
  have hx := h.dp.trans_le h.deep
  obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
  have hu : r ∉ narrow n X₀ D₀ := fun i => hg (mem_union_right _ (mem_union_left _ i))
  have hv : r ∉ stain n X₀ := fun i => hg (mem_union_right _ (mem_union_right _ i))
  have hl : ∀ p ∈ r.primeFactorsList, X₀ ≤ (p:ℝ) := by
    intro p hp
    by_contra! hy
    have ha := near_floor h.dp hx.le (mem_filter.mp hm).2.2.2.2 hh p hp
    obtain ⟨hq,hd⟩ := (Nat.mem_primeFactorsList (by omega : r ≠ 0)).mp hp
    have hy' : p ∈ Icc 1 n := mem_Icc.mpr ⟨hq.pos,(Nat.le_of_dvd hr1 hd).trans hr2⟩
    have hm' : |(p:ℝ)-X₀| ≤ X₀/D₀ := by rw [abs_of_neg (by linarith)];linarith
    exact hu (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hy',hm'⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hd⟩⟩)
  refine mem_filter.mpr ⟨hc,hr1,by have := (mem_Icc.mp hc).2;omega,?_,hl⟩
  by_contra he
  refine hv (mem_filter.mpr ⟨hr,he,fun p hp => ?_⟩)
  exact (Nat.floor_lt (by positivity)).mpr (by linarith [hl p hp])

#print axioms inside_zone

end ZwsAudit.Grid
end
