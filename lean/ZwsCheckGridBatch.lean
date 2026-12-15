import ZwsCheckGridCodes
import ZwsCheckGridLocal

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


theorem card_keys (hh : Range n j D₀ ε) (hs : ∀ m ∈ S, High n j m)
    (hD : ∀ m ∈ S, spaced n j D₀ m) (k : ℕ) :
    ((keys n k S D₀).card:ℝ) ≤ (n:ℝ)^(1/(4*(j:ℝ))) := by
  by_cases hp : (pack n k S).Nonempty
  · obtain ⟨f,hf⟩ := hp
    obtain ⟨ha,hb⟩ := pack_iff.mp hf
    have hv := (hs _ hb).2.1
    have hz := Nat.cast_le (α:=ℝ) |>.mpr (code_count hh.dp (pack n k S)
      (show pack n k S ⊆ boxes n k from filter_subset _ _))
    rw [Nat.cast_pow] at hz
    exact hz.trans (enough hh.dp hh.jpos (primed ha) (by omega) (hD _ hb))
  rw [keys,not_nonempty_iff_eq_empty.mp hp,image_empty,card_empty,Nat.cast_zero]
  positivity

theorem pack_estimate (st : State n j D₀ ε t δ c) (hs : ∀ m ∈ S, High n j m)
    (hD : ∀ m ∈ S, spaced n j D₀ m) (hc : controls n D₀ S w F) (k : ℕ) :
    (∑ f ∈ pack n k S, w (Box.val f) * pay n (Box.val f)) ≤
      (∑ g ∈ pack n k (pile n k), F (Box.val g)) * factor n ε c +
        (n:ℝ)^(1/(4*(j:ℝ))) * (n:ℝ)^(1-δ) := by
  have ht := sum_le_sum (fun z hz => one_cell (k:=k) st hs hc (z:=z) hz)
    (s:=keys n k S D₀)
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul] at ht
  unfold group at ht
  rw [sum_fiberwise_eq_sum_filter,sum_fiberwise_eq_sum_filter,filter_true_of_mem
      (fun f hf => show key D₀ f ∈ keys n k S D₀ from mem_image_of_mem _ hf)] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun g _ _ => hc.2.1 _)) st.nn)
    (mul_le_mul_of_nonneg_right (card_keys st.geometry hs hD k) (by positivity)))

#print axioms pack_estimate

end ZwsAudit.Grid
end
