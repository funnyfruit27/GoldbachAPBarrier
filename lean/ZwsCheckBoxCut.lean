import ZwsCheckBoxCover
import ZwsCheckFlipJoint

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

open ZwsAudit.Hinge
variable {F₀ : Finset Tile}

def cloud (n : ℕ) (t : ℝ) := Flip.higher n (n/2) (5*n/8) t (1/100)
def signal (n : ℕ) (y : ℝ) (p : ℕ) :=
  Real.log n * mark n (spline (1/100) y) (n-p) / spanFactor (1/100) y
def carried (n : ℕ) (y : ℝ) (S : Finset ℕ) :=
  ∑ p ∈ S, logWeight p * signal n y p

def covered (n : ℕ) (y : ℝ) (F₀ : Finset Tile) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, signal n y p ≤ exposure F₀ (n-p)

def retained (n : ℕ) (t y : ℝ) (S : Finset ℕ) :=
  carried n y (cloud n t \ S)

theorem join (hs : S ⊆ cloud n t) (y : ℝ) :
    retained n t y S + carried n y S = Flip.residual n t (1/100) y := by
  rw [retained,carried,carried,sum_sdiff hs,Flip.residual,Hinge.total,mul_sum,Finset.sum_div]
  exact sum_congr rfl (fun p _ => by unfold signal;ring)

theorem within (hw : Window n (n/2) (5*n/8)) (ht : 0 < t)
    (hs : S ⊆ cloud n t) : S ⊆ samples (n/2) n := by
  intro p hp
  have h := (Flip.higher_range hw ht (hs hp)).1
  obtain ⟨ha,hp⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1,((mem_Ioc.mp ha).2).trans
    (by omega)⟩,hp⟩

def Trim (n j : ℕ) (t y c : ℝ) : Prop :=
  ∀ (F₀ : Finset Tile) (S : Finset ℕ), Valid n j F₀ → S ⊆ cloud n t →
    covered n y F₀ S → c * bench n < retained n t y S +
      volume F₀ * sigma n * (4+64/(j:ℝ))

theorem robust (g : Global) (hj : 32 ≤ j) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ y c : ℝ, c*bench n < Flip.residual n t (1/100) y → Trim n j t y (c-ε) := by
  filter_upwards [whole_window,aggregate g hj he] with n hw hh ev y c hc
  intro F₀ S hf hs hcover
  have hz := hh ev F₀ hf S (within (hw ev).1 ht hs)
  have hd : carried n y S ≤ ∑ p ∈ S, logWeight p * exposure F₀ (n-p) :=
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcover p hp) (Real.log_natCast_nonneg _)
  linarith only [hc,join hs y,hd.trans hz]

#print axioms join
#print axioms robust

end ZwsAudit.Box
end
