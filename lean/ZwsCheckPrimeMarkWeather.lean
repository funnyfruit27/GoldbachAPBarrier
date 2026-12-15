import ZwsCheckPrimeMarkSize
import ZwsCheckSieveDensity

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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
open SpectralChen.Wave

lemma all_corr (hn : 1 ≤ n) (hl : 4 ≤ log n) (hz : log n ≤ z) :
    sigma n ≤ 2 * exp 2 * ((∏' p : ℕ, twin p) * truncCorr n (head z)) := by
  have hp : head (log n) ⊆ head (z:ℝ) := by
    intro p hp
    obtain ⟨hx,hp⟩ := (mem_head (by linarith : 0 ≤ log n)).mp hp
    exact (mem_head (Nat.cast_nonneg _)).mpr ⟨hx.trans hz,hp⟩
  have ht : 0 ≤ ∏' p : ℕ, twin p := by
    rw [product_eq]
    exact (by norm_num : (0:ℝ) ≤ 1/2).trans primeProduct_lower
  refine (Sieve.strip hn hl).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ ht) (by positivity))
  exact prod_le_prod_of_subset_of_one_le₀ (inter_subset_inter_right hp)
    (fun p h => zero_le_one.trans (corr_spec (mem_inter.mp h).2).2.2.2)
    (fun p h _ => (corr_spec (mem_inter.mp h).2).2.2.2)

theorem rough_density :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, Even n →
      C * 2^i * sigma n ≤ log n * Sieve.density (localMass n) (head (cut n i)) := by
  let c := exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := exp_pos _
  refine ⟨c / (4*exp 2),by positivity,?_⟩
  intro i
  have ht : Tendsto (fun n : ℕ => ((cut n i):ℝ)) atTop atTop :=
    tendsto_atTop.2 fun A => by simpa only [pow_zero,mul_one] using cut_large i 0 A
  have hl := mertens_third_theorem_tendsto.comp ht
  filter_upwards [eventually_ge_atTop 2,logNatTop.eventually (eventually_ge_atTop 4),
    cut_large i 1 1,cut_ge_nat i 4,hl.eventually (lt_mem_nhds (show c/2 < c by linarith))]
    with n hn h0 hz hy h ev
  let P := head (cut n i)
  have hb : c/2 ≤ log (cut n i) * Sieve.base P := le_of_lt h
  have hp (p) (h : p ∈ P) := (Nat.mem_primesLE.mp h).2
  have hs : 0 ≤ (∏' p : ℕ, twin p) * truncCorr n P := by
    rw [product_eq]
    exact mul_nonneg ((by norm_num : (0:ℝ)≤1/2).trans primeProduct_lower)
      (prod_nonneg fun _ h => zero_le_one.trans (corr_spec (mem_inter.mp h).2).2.2.2)
  have hu := all_corr (z:=cut n i) (by omega : 1 ≤ n) h0 (by simpa using hz)
  have hw : c/(4*exp 2)*sigma n ≤ log (cut n i) * Sieve.density (localMass n) P := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c/(4*exp 2))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (density_base ev hp) (Real.log_natCast_nonneg _))
    have hw := mul_le_mul_of_nonneg_right hb hs
    change c/(4*exp 2) * (2*exp 2*((∏' p : ℕ, twin p)*truncCorr n P)) ≤ _
    rw [← mul_assoc,show c/(4*exp 2)*(2*exp 2)=c/2 by field_simp; norm_num]
    exact hw.trans_eq (by ring)
  have hd : 0 ≤ Sieve.density (localMass n) P := prod_nonneg fun p h =>
    sub_nonneg.mpr ((mass_bounds ev (hp p h)).2.1.trans (by norm_num))
  have he : (2:ℝ)^i * log (cut n i) ≤ log n := by
    have ha := log_order (brackets n i).1
    dsimp only at ha
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at ha
    exact ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hd)
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (2:ℝ)^i)).trans_eq (by ring))

#print axioms all_corr
#print axioms rough_density

end ZwsAudit.PrimeMark
end
