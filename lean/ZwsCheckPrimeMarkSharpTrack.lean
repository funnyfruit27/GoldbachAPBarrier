import ZwsCheckPrimeMarkSharpCover
import ZwsCheckPrimeMarkSharpCum

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma mesh_index (hx : 1 ≤ X) (hr : (s:ℝ) ≤ (X:ℝ)^(1/8:ℝ)) : s ≤ X := by
  have hp : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hm := hr.trans (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1/8:ℝ)≤1))
  rw [Real.rpow_one] at hm
  exact_mod_cast hm

lemma mesh_trace (g : Global) :
    ∀ᶠ X : ℕ in atTop, ∀ s : ℕ, 100 ≤ s → (s:ℝ) ≤ (X:ℝ)^(1/8:ℝ) →
    ∀ n : ℕ, X ≤ n → n ≤ 2*X → Even n → n ∉ meshBad X s →
    ∀ t : ℕ, start n ≤ t → t ≤ stop n →
      (s:ℝ)*|sharpCum n t - sharpCum n (meshPin X)| ≤ 5*capacityAt n := by
  filter_upwards [sharp_window g,eventually_ge_atTop 16,
    logNatTop.eventually (eventually_ge_atTop 8)] with X hw hx hl
  intro s hs hr n hn hu ev ho t ha hb
  have h0 : 1 ≤ s := by omega
  have hh := mesh_index (by omega) hr
  have ht : t ≤ 2*X := by unfold stop at hb; omega
  obtain ⟨j,hj,h1,h2,h3⟩ := mesh_bracket h0 ht
  obtain ⟨hu',ha',hb'⟩ := mesh_inside hs hh hn hu ha hb h1 h2 h3
  have h4 : 8 ≤ log n := le_trans hl (log_order hn)
  have h5 (i : ℕ) (hi : i < 2*s+2) (h : Surrounds n (meshNode X s i)) :
      (s:ℝ)*|sharpCum n (meshNode X s i) - sharpCum n (meshPin X)| ≤ 3*(n:ℝ) := by
    rw [sharp_any]
    exact hw n hn hu ev _ _ (mesh_frame (by omega) h4 hu' h) _ (by exact_mod_cast h0) hr
      (mesh_outside hn hu ev ho hi)
  refine sharp_sandwich (by omega) ev (by positivity) h1 h2 ?_
    (h5 _ (by omega) ha') (h5 _ hj hb')
  rw [h3,Nat.cast_add,add_sub_cancel_left]
  have := (mesh_mul (X:=X) h0).2
  exact_mod_cast (show s*meshStep X s ≤ 2*n by omega)

#print axioms mesh_index
#print axioms mesh_trace

end ZwsAudit.PrimeMark
end
