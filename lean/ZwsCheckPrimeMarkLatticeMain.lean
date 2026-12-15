import ZwsCheckPrimeMarkLatticeVolume
import ZwsCheckPrimeMarkLatticeClean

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

theorem congr_rate (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |duoBill n D H - congrMain n D H| ≤ ε * ((n:ℝ)/log n ^ A) := by
  obtain ⟨θ,ht,hv⟩ := volume_bound ha
  filter_upwards [gate_rate A (half_pos he),volume_pay ht A (half_pos he),hv,edge_available,
    eventually_ge_atTop 4096,test_exists 1 0] with n h1 h2 h3 hc hn hs D hd H hh
  have hz : 1 ≤ tunedCut n := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans hs.2.2
  have hm : powerAt n α ≤ 8*standard n :=
    (edge_limit (by omega : 1 ≤ n) ha.le le_rfl).trans (by omega)
  have hx := Icc_subset_Icc_right hm hd
  have hy := Icc_subset_Icc_right hm hh
  have hh' := lattice_count hn hz hc (mem_Icc.mp hx).2 (mem_Icc.mp hy).2
  have ha' := mul_le_mul_of_nonneg_right (h3 H (mem_Icc.mp hh).2)
    (by positivity : 0 ≤ 648 * log n ^ 18)
  have hw := hh'.trans ((mul_le_mul (h3 D (mem_Icc.mp hd).2) ha'
    (by positivity) (by positivity)).trans h2)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h1 D hx H hy),abs_le.mp hw]

def congrExcess (n D H : ℕ) :=
  capacityAt n / 4 + duoBase n D H - congrMain n D H - limitMass n

theorem congr_result (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |congrExcess n D H - trueExcess n| ≤ ε * logUnit n A := by
  filter_upwards [duo_rate g ha A (half_pos he),congr_rate ha A (half_pos he),
    eventually_ge_atTop 2] with n ht hu hn ev D hd H hh
  have hx := (hu D hd H hh).trans (mul_le_mul_of_nonneg_left (pay_log hn ev A) (half_pos he).le)
  have hy := abs_le.mp (ht ev D hd H hh)
  unfold duoExcess at hy
  rw [congrExcess,abs_le]
  constructor <;> linarith only [hy,abs_le.mp hx]

#print axioms congr_rate
#print axioms congr_result

end ZwsAudit.PrimeMark
end
