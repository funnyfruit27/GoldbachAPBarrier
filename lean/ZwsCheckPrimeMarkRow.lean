import ZwsCheckPrimeMarkMultiple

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

lemma wide_enough (hr : R^2 ≤ n) (hx : 1 ≤ cut n 6) :
    R * (cut n 6)^12 ≤ n := by
  have ht : (cut n 6)^24 ≤ n :=
    (Nat.pow_le_pow_right hx (by decide : 24 ≤ 2^6)).trans (brackets n 6).1
  refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) ?_
  rw [mul_pow,← pow_mul]
  exact (Nat.mul_le_mul hr ht).trans_eq (sq _).symm

lemma cut_grows (i : ℕ) : Tendsto (fun n => cut n i) atTop atTop :=
  tendsto_atTop.2 fun m => cut_ge_nat i m

theorem flexible :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 6 ≤ i → ∀ᶠ n : ℕ in atTop, Even n →
    ∀ R : ℕ, 0 < R → beyond (cut n i) R → R^2 ≤ n →
    ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n i) p) →
      (∀ p ∈ U, R ∣ p ∧ beyond (cut n 6) p) →
      U.card * log n ^ 2 ≤ C * 2^i * capacityAt n / R := by
  obtain ⟨C,hc,h⟩ := broad
  obtain ⟨z,hz⟩ := eventually_atTop.1 h
  refine ⟨256 * (16*C+10),by positivity,?_⟩
  intro i hi
  filter_upwards [eventually_ge_atTop 2,cut_ge_nat i 4,cut_ge_nat i z] with n hn hz1 hz2 ev R hr hu hb U hg hv
  have hle := cut_dec n hi
  have hL := log_ratio (by omega : 1 ≤ n) hz1
  have hM := log_ratio (by omega : 1 ≤ n) (hz1.trans hle)
  have hs := Real.log_pos (show (1:ℝ) < cut n i by exact_mod_cast (by omega : 1 < cut n i))
  have ht := hs.trans_le (log_order hle)
  have he := two_depth hn ev hz1 hle hr hu (wide_enough hb (by omega)) hc
    (hz _ hz2 _ hle) hg hv
  have hall := mul_le_mul ((div_le_iff₀ ht).mp hM) ((div_le_iff₀ hs).mp hL)
    (log_nn n) (by positivity)
  have ha := mul_le_mul_of_nonneg_left hall (by positivity : 0 ≤ (U.card:ℝ)*R)
  have hw := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 256 * (2:ℝ)^i)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < R)]
  rw [pow_succ (2:ℝ) i] at ha
  norm_num at ha
  linarith only [ha,hw]

#print axioms wide_enough
#print axioms cut_grows
#print axioms flexible

end ZwsAudit.PrimeMark
end
