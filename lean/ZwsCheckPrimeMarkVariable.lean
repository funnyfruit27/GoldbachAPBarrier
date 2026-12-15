import ZwsCheckPrimeMarkCofactor
import ZwsCheckPrimeMarkPeaks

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

def primaryLevel (l : ℕ) := 32*l+20
def secondLevel (l : ℕ) := 31*l
def factorLevel (l : ℕ) := l+6

lemma level_spare (l : ℕ) : slots (primaryLevel l)*2^(secondLevel l) ≤ 2^(primaryLevel l) := by
  have h1 : 32*l+20+3 ≤ 32*(l+1) := by omega
  have h2 : l+1 ≤ 2^l := Nat.lt_two_pow_self
  have h3 : 32*2054 ≤ (2:ℕ)^20 := by decide
  have h4 : slots (primaryLevel l) ≤ 2^(l+20) := by
    calc
      _ ≤ 32*(l+1)*2054 := Nat.mul_le_mul_right 2054 h1
      _ = (l+1)*(32*2054) := by rw [mul_comm 32, mul_assoc]
      _ ≤ 2^l*2^20 := Nat.mul_le_mul h2 h3
      _ = _ := (pow_add (2:ℕ) l 20).symm
  refine (Nat.mul_le_mul_right (2^(secondLevel l)) h4).trans_eq ?_
  rw [← pow_add,show l+20+secondLevel l = primaryLevel l by unfold secondLevel primaryLevel; omega]

lemma primary_grows : Tendsto primaryLevel atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop m] with l hl
  unfold primaryLevel
  omega

theorem varying_cofactor :
    ∃ C : ℝ, 0 < C ∧ ∀ i v : ℕ, 6 ≤ v → v ≤ i → ∀ᶠ n : ℕ in atTop, Even n →
    ∀ R : ℕ, 0 < R → beyond (cut n i) R → R^2 ≤ n →
    ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n i) p) →
      (∀ p ∈ U, R ∣ p ∧ beyond (cut n v) (p/R)) →
      U.card * log n ^ 2 ≤ C * 2^(v+i) * capacityAt n / R := by
  obtain ⟨C,hc,h⟩ := broad
  obtain ⟨z,hz⟩ := eventually_atTop.1 h
  refine ⟨4 * (16*C+10),by positivity,?_⟩
  intro i v hv0 hi
  filter_upwards [eventually_ge_atTop 2,cut_ge_nat i 4,cut_ge_nat i z] with n hn hz1 hz2 ev R hr hu hb U hg hv
  have hle := cut_dec n hi
  have hL := log_ratio (by omega : 1 ≤ n) hz1
  have hM := log_ratio (by omega : 1 ≤ n) (hz1.trans hle)
  have hs := Real.log_pos (show (1:ℝ) < cut n i by exact_mod_cast (by omega : 1 < cut n i))
  have ht := hs.trans_le (log_order hle)
  have he := cofactor_sieve hn ev hz1 hle hr hu ((Nat.mul_le_mul_left R (Nat.pow_le_pow_left (cut_dec n hv0) _)).trans
      (wide_enough hb (by exact le_trans (by omega : 1 ≤ cut n v) (cut_dec n hv0)))) hc
    (hz _ hz2 _ hle) hg hv
  have hall := mul_le_mul ((div_le_iff₀ ht).mp hM) ((div_le_iff₀ hs).mp hL)
    (log_nn n) (by positivity)
  have ha := mul_le_mul_of_nonneg_left hall (by positivity : 0 ≤ (U.card:ℝ)*R)
  have hw := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * (2:ℝ)^(v+i))
  rw [le_div_iff₀ (by positivity : (0:ℝ) < R)]
  rw [pow_succ (2:ℝ) i,pow_succ (2:ℝ) v] at ha
  rw [pow_add] at hw ⊢
  linarith only [ha,hw]

#print axioms level_spare
#print axioms primary_grows
#print axioms varying_cofactor

end ZwsAudit.PrimeMark
end
