import ZwsCheckGridGroup
import ZwsCheckGridFlat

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


structure State (n j : ℕ) (D₀ ε t δ c : ℝ) : Prop where
  geometry : Range n j D₀ ε
  estimate : Estimate n j t δ c
  threshold : Cap.level n t ≤ n/2
  cost : 0 ≤ c
  positive : 2 ≤ n
  parity : Even n

def factor (n : ℕ) (ε c : ℝ) := (1+ε)*sigma n*c

theorem State.nn (st : State n j D₀ ε t δ c) : 0 ≤ factor n ε c :=
  mul_nonneg (mul_nonneg (by linarith [st.geometry.pos])
    (zero_le_one.trans (sigma_ge st.positive st.parity))) st.cost

theorem one_cell (st : State n j D₀ ε t δ c) (hs : ∀ m ∈ S, High n j m)
    (hc : controls n D₀ S w F) (hz : z ∈ keys n k S D₀) :
    (∑ f ∈ group n S D₀ z, w (Box.val f) * pay n (Box.val f)) ≤
      (∑ g ∈ group n (pile n k) D₀ z, F (Box.val g)) * factor n ε c + (n:ℝ)^(1-δ) := by
  obtain ⟨f,hf,hmax⟩ := exists_max_image (group n S D₀ z) (fun f => w (Box.val f)) (present hz)
  have hh := st.geometry
  have hx := group_mem hf
  have hd := into_cell hh.dp hf
  obtain ⟨hw,hw'⟩ := hc.1 _ hx
  have h1 : (∑ g ∈ group n S D₀ z, w (Box.val g) * pay n (Box.val g)) ≤
      w (Box.val f) * ∑ g ∈ cell D₀ z, pay n (Box.val g) := by
    rw [mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (into_cell hh.dp)
      (fun g _ _ => mul_nonneg hw (pay_nn _ _)))
    exact fun g hg => mul_le_mul_of_nonneg_right (hmax g hg) (pay_nn _ _)
  have h2 := flatten hh st.estimate st.threshold hd (hs _ hx) st.cost st.positive st.parity
  have hh' := full hh hs hz
  have h3 : w (Box.val f) * (cell D₀ z).card ≤
      ∑ g ∈ group n (pile n k) D₀ z, F (Box.val g) := by
    rw [← hh',mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun g hg => ?_
    obtain ⟨ha,hb,_⟩ := pile_iff.mp (group_mem hg)
    exact hc.2.2 _ hx _ (mem_Icc.mpr ⟨ha,hb⟩) (cell_hist hh.dp hd (into_cell hh.dp hg))
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 hw)).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h3 st.nn) (mul_le_of_le_one_left
    (by positivity) hw')

#print axioms one_cell

end ZwsAudit.Grid
end
