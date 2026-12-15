import ZwsCheckGridExtend
import ZwsCheckGridMesh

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


theorem local_price (h : Regular n D₀ X₀)
    (ht : Transfer n D₀ δ c (domain n X₀)) (hn : 2 ≤ n) (ev : Even n)
    (hc : 0 ≤ c) (hb : 2*b < n) (hw : Flat D₀ x (zone n a b X₀) w) :
    (∑ m ∈ zone n a b X₀, w m * theta (n-m)) ≤
      (∑ m ∈ zone n a b X₀, w m) * (sigma n*c) +
        ((n*x + 20*Real.log n*((n:ℝ)/D₀))*(sigma n*c) + (n:ℝ)^(1-δ)) := by
  have hz := ht _ _ _ (fun m hm => (mem_filter.mp hm).2) (valid h hb hw)
  rw [← add_assoc,← add_mul,← add_assoc]
  have he : zone n a b X₀ ⊆ Icc 1 n := fun _ hm => held hm
  exact hz.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    ((extend_sum he _ w x).trans (add_le_add_right (defect_count h a b) _))
    (mul_nonneg (zero_le_one.trans (sigma_ge hn ev)) hc)) _)

theorem regular (hj : 32 ≤ j) (hx : 0 < x) (hx' : x ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Regular n ((n:ℝ)^(x/(8*j))) ((n:ℝ)^x) := by
  have hp : (32:ℝ) ≤ j := by exact_mod_cast hj
  have ht : x/(8*j) ≤ x := div_le_self hx.le (by linarith)
  filter_upwards [fine_enough hj hx,Box.log_high 4,eventually_ge_atTop 1] with n hf hl hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hl,hf.1,Real.rpow_le_rpow_of_exponent_le hn' ht,?_⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hx'

#print axioms local_price
#print axioms regular

end ZwsAudit.Grid
end
