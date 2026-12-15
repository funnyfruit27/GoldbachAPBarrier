import ZwsCheckPrimeMarkSharpFamily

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

def meshCoeff (B : ℕ) (ε : ℝ) := 100 + 11*2^B/ε

lemma mesh_tune (B : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ s : ℕ, 100 ≤ s ∧
      (s:ℝ) ≤ (X:ℝ)^(1/8:ℝ) ∧ (s:ℝ) ≤ (meshCoeff B ε + 1)*log X^B ∧
        ∀ n : ℕ, X ≤ n → n ≤ 2*X → 11 * log n^B ≤ (s:ℝ)*ε := by
  filter_upwards [logs_small B (meshCoeff B ε + 1) (by norm_num : (0:ℝ)<1/8),
    logNatTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2] with X h hl hx
  let s := ⌈meshCoeff B ε * log X^B⌉₊
  have hp : (1:ℝ) ≤ log X := hl
  have h1 := one_le_pow₀ hp (n:=B)
  have h2 : 100 ≤ meshCoeff B ε := le_add_of_nonneg_right (by positivity)
  have h3 : meshCoeff B ε * log X^B ≤ (s:ℝ) := Nat.le_ceil _
  have h4 : (s:ℝ) ≤ meshCoeff B ε * log X^B + 1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ meshCoeff B ε*log X^B) |>.le
  have hs : (s:ℝ) ≤ (meshCoeff B ε+1)*log X^B := by linarith only [h1,h4]
  refine ⟨s,?_,hs.trans h,hs,?_⟩
  · exact_mod_cast (h2.trans ((le_mul_of_one_le_right (by positivity) h1).trans h3))
  intro n hn hu
  have hm : log n ≤ 2*log X := by
    have hi := log_order hu
    change log n ≤ log (↑(2*X:ℕ):ℝ) at hi
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at hi
    have hv := log_order hx
    change log (↑(2:ℕ):ℝ) ≤ log X at hv
    norm_num at hv
    linarith only [hi,hv]
  have h5 := pow_le_pow_left₀ (log_nn n) hm B
  rw [mul_pow] at h5
  have h6 := mul_le_mul_of_nonneg_right h3 he.le
  rw [meshCoeff,add_mul,add_mul,mul_assoc (11*2^B/ε),mul_comm (log X^B) ε,← mul_assoc (11*2^B/ε),
    div_mul_cancel₀ _ he.ne'] at h6
  linarith only [h5,h6,show 0 ≤ log X^B*ε by positivity]

lemma mesh_log_bound (hs : 100 ≤ s) (hn : 2 ≤ n) (ev : Even n)
    (hb : 11*log n^B ≤ (s:ℝ)*ε)
    (hf : (s:ℝ)*|C| ≤ 11*capacityAt n) : |C| ≤ ε*logUnit n B := by
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have h0 := capacity_nonneg hn ev
  rw [logUnit,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<s)
  linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ log n^B by positivity),
    mul_le_mul_of_nonneg_right hb h0]

#print axioms mesh_tune
#print axioms mesh_log_bound

end ZwsAudit.PrimeMark
end
