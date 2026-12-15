import ZwsCheckPrimeMarkRamChecked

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

def meanAt (n D p : ℕ) := (boundaryForm n D p).avg

def separatedMain (n D H : ℕ) :=
  sigma n * ∑ p ∈ centralZone n, meanAt n D p * meanAt n H (n-p)

lemma congr_dual (n D H : ℕ) :
    congrMain n D H = ∑ p ∈ centralZone n,
      (boundaryForm n D p).dual (boundaryForm n H (n-p)) n := by
  simp only [congrMain,congrExpected,mul_sum,DivForm.dual,boundaryForm]
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
  rw [sum_comm (s:=latticeBox n D)]

lemma zone_card (n : ℕ) : (centralZone n).card ≤ n := by
  rw [centralZone,Nat.card_Ioc,Coupled.start,Coupled.stop]
  omega

theorem split_rate (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |congrMain n D H - separatedMain n D H| ≤ ε * ((n:ℝ)/log n ^ A) := by
  filter_upwards [ram_window ha,ram_separate (ι:=Triplet) (κ:=Triplet) A he]
    with n h1 h2 ev D hd H hh
  rw [congr_dual,separatedMain,mul_sum,← sum_sub_distrib]
  have ht := log_nn n
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _p ∈ centralZone n, ε / log n ^ A := by
      refine sum_le_sum fun p hp => h2 ev _ _ (boundary_prepared (h1 D hd)
        (zone_info (h1 D hd).large hp).2.1.le) (boundary_prepared (h1 H hh) (Nat.sub_le ..))
    _ = ((centralZone n).card:ℝ)*(ε / log n ^ A) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ)*(ε / log n ^ A) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (zone_card n))
      (by positivity)
    _ = _ := by ring

theorem separated_bill (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |duoBill n D H - separatedMain n D H| ≤ ε * ((n:ℝ)/log n ^ A) := by
  filter_upwards [congr_rate ha A (half_pos he),split_rate ha A (half_pos he)]
    with n ht hu ev D hd H hh
  exact (abs_sub_le _ (congrMain n D H) _).trans ((add_le_add (ht D hd H hh)
    (hu ev D hd H hh)).trans_eq (by ring))

def separatedExcess (n D H : ℕ) :=
  capacityAt n / 4 + duoBase n D H - separatedMain n D H - limitMass n

theorem separated_result (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |separatedExcess n D H - trueExcess n| ≤ ε * logUnit n A := by
  filter_upwards [duo_rate g ha A (half_pos he),separated_bill ha A (half_pos he),
    eventually_ge_atTop 2] with n ht hu hn ev D hd H hh
  have hx := (hu ev D hd H hh).trans (mul_le_mul_of_nonneg_left (pay_log hn ev A) (half_pos he).le)
  have hy := abs_le.mp (ht ev D hd H hh)
  unfold duoExcess at hy
  rw [separatedExcess,abs_le]
  constructor <;> linarith only [hy,abs_le.mp hx]

#print axioms congr_dual
#print axioms zone_card
#print axioms split_rate
#print axioms separated_bill
#print axioms separated_result

end ZwsAudit.PrimeMark
end
