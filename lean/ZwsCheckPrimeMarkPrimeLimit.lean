import ZwsCheckPrimeMarkMeter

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
open SpectralChen.Wave

def mConst := exp (-Real.eulerMascheroniConstant) / 4

lemma mConst_pos : 0 < mConst := by unfold mConst;positivity

lemma index_cmp (_hn : 1 ≤ n) (hz : 2 ≤ cut n i) :
    (2:ℝ)^i ≤ log n / log (cut n i) ∧
      log n / log (cut n i) ≤ 2^i + 2^i*log 2/log (cut n i) := by
  have ht := Real.log_pos (show (1:ℝ) < cut n i by exact_mod_cast hz)
  have hx := log_order (brackets n i).1
  dsimp only at hx
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at hx
  have hh : cut n i + 1 ≤ 2 * cut n i := by omega
  have he := log_order ((brackets n i).2.le.trans (Nat.pow_le_pow_left hh _))
  dsimp only at he
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Real.log_pow,
    Real.log_mul (by norm_num) (by positivity),Nat.cast_pow,Nat.cast_ofNat] at he
  rw [le_div_iff₀ ht,div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
  exact ⟨hx,by linarith only [he]⟩

lemma index_tends (i : ℕ) :
    Tendsto (fun n : ℕ => log n / log (cut n i)) atTop (𝓝 ((2:ℝ)^i)) := by
  have hh : Tendsto (fun n : ℕ => log (cut n i)) atTop atTop := logNatTop.comp (cut_grows i)
  have hv : Tendsto (fun n : ℕ => (2:ℝ)^i*log 2/log (cut n i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hh
  have ht := (tendsto_const_nhds (x:=(2:ℝ)^i)).add hv
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [cut_ge_nat i 2,eventually_ge_atTop 1] with n hz hn
    exact (index_cmp hn hz).1
  filter_upwards [cut_ge_nat i 2,eventually_ge_atTop 1] with n hz hn
  exact (index_cmp hn hz).2

lemma mertens_tends (i : ℕ) :
    Tendsto (fun n : ℕ => log (cut n i) * Sieve.base (head (cut n i))) atTop (𝓝 (4*mConst)) := by
  have ht : Tendsto (fun n : ℕ => ((cut n i):ℝ)) atTop atTop :=
    tendsto_atTop.2 fun A => by simpa only [pow_zero,mul_one] using cut_large i 0 A
  rw [mConst,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact mertens_third_theorem_tendsto.comp ht

#print axioms mConst_pos
#print axioms index_cmp
#print axioms index_tends
#print axioms mertens_tends

end ZwsAudit.PrimeMark
end
