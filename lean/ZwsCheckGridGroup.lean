import ZwsCheckGridPack
import ZwsCheckGridSetup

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


def keys (n k : ℕ) (S : Finset ℕ) (D₀ : ℝ) := (pack n k S).image (key D₀)
def group (n : ℕ) (S : Finset ℕ) (D₀ : ℝ) (z : Fin k → ℕ) :=
  (pack n k S).filter (fun f => key D₀ f = z)

theorem present (hz : z ∈ keys n k S D₀) : (group n S D₀ z).Nonempty := by
  obtain ⟨f,hf,he⟩ := mem_image.mp hz
  exact ⟨f,mem_filter.mpr ⟨hf,he⟩⟩

theorem group_mem (hg : f ∈ group n S D₀ z) : Box.val f ∈ S :=
  (pack_iff.mp (mem_filter.mp hg).1).2

theorem into_cell (hd : 0 < D₀) : group n S D₀ z ⊆ cell D₀ z := by
  intro f hf
  obtain ⟨h1,h2⟩ := mem_filter.mp hf
  exact (cell_iff hd).mpr ⟨primed (pack_iff.mp h1).1,h2⟩

theorem full (hh : Range n j D₀ ε) (hs : ∀ m ∈ S, High n j m)
    (hz : z ∈ keys n k S D₀) :
    group n (pile n k) D₀ z = cell D₀ z := by
  obtain ⟨f,hf⟩ := present hz
  have hf' := into_cell hh.dp hf
  obtain ⟨hp,he⟩ := (cell_iff hh.dp).mp hf'
  have hl := (fits_cell hh hp (hs _ (group_mem hf))).1
  rw [he] at hl
  refine Subset.antisymm (into_cell hh.dp) fun g hg => ?_
  have hv := val_le hl hg
  obtain ⟨hq,hq'⟩ := (cell_iff hh.dp).mp hg
  exact mem_filter.mpr ⟨pack_iff.mpr ⟨boxed hq hv,pile_iff.mpr
    ⟨val_pos hg,hv,rank_val hq⟩⟩,hq'⟩

def controls (n : ℕ) (D₀ : ℝ) (S : Finset ℕ) (w F : ℕ → ℝ) : Prop :=
  (∀ m ∈ S, 0 ≤ w m ∧ w m ≤ 1) ∧ (∀ m, 0 ≤ F m) ∧
  ∀ m ∈ S, ∀ r ∈ Icc 1 n, (hist D₀ m).Perm (hist D₀ r) → w m ≤ F r

#print axioms full

end ZwsAudit.Grid
end
