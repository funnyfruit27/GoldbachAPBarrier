import ZwsCheckPrimeMarkPolarDrop
import ZwsCheckPrimeMarkPolarBox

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

def polarCRT (n D E H F : ℕ) :=
  ∑ z ∈ polarBox n D E, ∑ w ∈ polarBox n H F, congrExpected n z w
def polarSep (n D E H F : ℕ) :=
  sigma n * ∑ p ∈ centralZone n, polarMean n D E p * polarMean n H F (n-p)

lemma polar_expansion (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hd : D ≤ 8*standard n)
    (hh : H ≤ 8*standard n) :
    polarGateSum n D E H F =
    ∑ z ∈ polarBox n D E, ∑ w ∈ polarBox n H F, ∑ p ∈ centralZone n, congrValue n z w p := by
  conv_rhs =>
    arg 2
    ext z
    rw [sum_comm]
  rw [sum_comm (s:=polarBox n D E)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,_,_,_,h1,h2⟩ := zone_info hn hp
  rw [polarGatePair,polar_frozen hz h1 hd,polar_frozen hz h2 hh]
  simp only [DivForm.evalAt,polarForm]
  rw [sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h3 : latticeMod z ∣ p <;> by_cases h4 : latticeMod w ∣ n-p <;>
    simp [congrValue,pairMask,divides,h3,h4]

lemma polar_count (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hc : logPrices n)
    (hd : D ≤ 8*standard n) (hh : H ≤ 8*standard n) (he : E ≤ D) (hf : F ≤ H) :
    |polarGateSum n D E H F - polarCRT n D E H F| ≤
      (polarBox n D E).card * ((polarBox n H F).card * (648 * log n ^ 18)) := by
  rw [polar_expansion hn hz hd hh,polarCRT,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z h1 => ?_)
  rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ h2 => congr_local hn hc hd hh (polar_sub he h1) (polar_sub hf h2))

lemma polar_dual (n D E H F : ℕ) :
    polarCRT n D E H F = ∑ p ∈ centralZone n,
      (polarForm n D E p).dual (polarForm n H F (n-p)) n := by
  simp only [polarCRT,congrExpected,mul_sum,DivForm.dual,polarForm]
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
  rw [sum_comm (s:=polarBox n D E)]

theorem polar_split (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E H F, polarRange n α D E → polarRange n α H F →
      |polarCRT n D E H F - polarSep n D E H F| ≤ ε * ((n:ℝ)/log n ^ A) := by
  filter_upwards [ram_window ha,ram_separate (ι:=Triplet) (κ:=Triplet) A he]
    with n h1 h2 ev D E H F hd hh
  rw [polar_dual,polarSep,mul_sum,← sum_sub_distrib]
  have ht := log_nn n
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _p ∈ centralZone n, ε / log n ^ A := by
      refine sum_le_sum fun p hp => h2 ev _ _ (polar_prepared (h1 D hd.1) (mem_Icc.mp hd.2).2
        (zone_info (h1 D hd.1).large hp).2.1.le) (polar_prepared (h1 H hh.1) (mem_Icc.mp hh.2).2 (Nat.sub_le ..))
    _ = ((centralZone n).card:ℝ)*(ε / log n ^ A) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ)*(ε / log n ^ A) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (zone_card n))
      (by positivity)
    _ = _ := by ring

#print axioms polar_expansion
#print axioms polar_count
#print axioms polar_dual
#print axioms polar_split

end ZwsAudit.PrimeMark
end
