import ZwsCheckGridBorder
import ZwsCheckGridNear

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

def zone (n a b : ℕ) (X₀ : ℝ) := (Icc a b).filter (domain n X₀)

def defects (n a b : ℕ) (D₀ X₀ : ℝ) :=
  (bandSet n a (spread n D₀) ∪ bandSet n b (spread n D₀)) ∪
    (narrow n X₀ D₀ ∪ stain n X₀)

structure Regular (n : ℕ) (D₀ X₀ : ℝ) : Prop where
  large : 4 ≤ Real.log n
  fine : 2*Real.log n^2 ≤ D₀
  deep : D₀ ≤ X₀
  fits : X₀ ≤ n

theorem Regular.eight (h : Regular n D₀ X₀) : 8 ≤ D₀ := by nlinarith [h.large,h.fine]

theorem Regular.dp (h : Regular n D₀ X₀) : 0 < D₀ := by linarith [h.eight]

theorem held (hm : m ∈ zone n a b X₀) : m ∈ Icc 1 n := by
  obtain ⟨_,h1,h2,_⟩ := mem_filter.mp hm
  exact mem_Icc.mpr ⟨h1,by omega⟩

theorem defect_count (h : Regular n D₀ X₀) (a b : ℕ) :
    ((defects n a b D₀ X₀).card:ℝ) ≤ 20*Real.log n * ((n:ℝ)/D₀) := by
  have hp := h.dp
  have hl := h.large
  have hh : 1 ≤ (n:ℝ)/D₀ := (one_le_div hp).mpr (h.deep.trans h.fits)
  have hz : 0 ≤ spread n D₀ := mul_nonneg (by linarith) (by linarith)
  have hu (A B : Finset ℕ) : ((A ∪ B).card:ℝ) ≤ A.card + (B.card:ℝ) := by
    exact_mod_cast card_union_le A B
  rw [defects]
  refine (hu _ _).trans ((add_le_add (hu _ _) (hu _ _)).trans ?_)
  have ha := band_card n hz a
  have hb := band_card n hz b
  have hc := narrow_bound (by linarith [h.eight] : 2 ≤ D₀) h.deep n
  have hd := stain_bound h.eight h.deep h.fits
  unfold spread at ha hb ⊢
  linarith only [ha,hb,hc,hd,hh,mul_le_mul_of_nonneg_right hl (zero_le_one.trans hh)]

#print axioms defect_count

end ZwsAudit.Grid
end
