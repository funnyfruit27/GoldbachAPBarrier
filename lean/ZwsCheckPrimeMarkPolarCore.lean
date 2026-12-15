import ZwsCheckPrimeMarkNormMain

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

/-- The ordered arguments can be chosen with E ≤ D and F ≤ H. -/
def polarX (n D E p : ℕ) :=
  log p * leanRatio (standard n) D p * leanRatio (standard n) E p

def polarR (n D E p : ℕ) := crossX n E p - polarX n D E p
def polarBase (n D E H F : ℕ) := joint n (polarX n D E) (polarX n H F)
def polarBill (n D E H F : ℕ) := joint n (polarR n D E) (polarR n H F)

lemma polar_symm (n D E : ℕ) : polarX n D E = polarX n E D := by
  funext x
  rw [polarX,polarX,mul_right_comm]

lemma polar_lapse (hl : 1 ≤ log p) (n D E : ℕ) :
    polarR n D E p = log p * (leanRatio (standard n) (8*standard n) p -
      leanRatio (standard n) D p) * leanRatio (standard n) E p := by
  have ht : log p * leanRatio (standard n) (8*standard n) p =
      Tune.profile (standard n) p := by
    rw [lean_ratio hl,full_profile,mul_div_cancel₀ _ (by linarith : log p ≠ 0)]
  rw [polarR,crossX,polarX,mul_sub,ht,sub_mul]

lemma polar_triple (n D H F : ℕ) :
    tripleSum n D H F = joint n (crossX n D) (polarX n H F) := by
  unfold tripleSum measureX joint twinSet
  refine sum_congr rfl fun p _ => ?_
  rw [threeTerms,crossX,polarX,signedValue,baseValue]
  ring

lemma polar_identity (hn : 4096 ≤ n) (D E H F : ℕ) :
    polarBase n D E H F - polarBill n D E H F =
      tripleSum n E H F + tripleSum n F D E - tripleSum n E F (8*standard n) := by
  rw [polarBase,polarBill,polar_triple,polar_triple,triple_cross hn,
      joint_comm n (crossX n F) (polarX n D E)]
  simp only [joint,polarR,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def polarRange (n : ℕ) (α : ℝ) (D E : ℕ) :=
  D ∈ Icc 1 (powerAt n α) ∧ E ∈ Icc 1 D

lemma polarRange.both (h : polarRange n α D E) : E ∈ Icc 1 (powerAt n α) :=
  Icc_subset_Icc_right (mem_Icc.mp h.1).2 h.2

theorem polar_rate (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E H F, polarRange n α D E → polarRange n α H F →
      |capacityAt n/4 + polarBase n D E H F - polarBill n D E H F -
        n * centralMass n| ≤ ε * logUnit n A := by
  filter_upwards [triple_rate g ha A (show 0 < ε/4 by positivity),eventually_ge_atTop 4096,
    endpoint_rate A (show 0 < ε/4 by positivity)] with n ht hn hx ev D E H F hd hh
  obtain ⟨_,h1⟩ := standard_upper hn
  have hm : powerAt n α ≤ 8*standard n :=
    (edge_limit (by omega : 1 ≤ n) ha.le le_rfl).trans (by omega)
  have hy := Icc_subset_Icc_right hm hd.both
  have hz := Icc_subset_Icc_right hm hh.both
  have hi := abs_le.mp (ht ev E hd.both H hh.1 F hz)
  have hj := abs_le.mp (ht ev F hh.both D hd.1 E hy)
  have hk := abs_le.mp (ht ev E hd.both F hh.both _ (mem_Icc.mpr ⟨by omega,le_rfl⟩))
  unfold errorAt at hi hj hk
  rw [total_pair (by omega : 1 ≤ n)] at hi hj hk
  rw [abs_le]
  constructor <;> linarith only [hi,hj,hk,abs_le.mp (hx ev),polar_identity hn D E H F]

#print axioms polar_symm
#print axioms polar_lapse
#print axioms polar_triple
#print axioms polar_identity
#print axioms polarRange.both
#print axioms polar_rate

end ZwsAudit.PrimeMark
end
