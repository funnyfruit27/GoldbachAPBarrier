import ZwsCheckPrimeMarkEdgeThree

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

lemma triple_square (n D H : ℕ) :
    tripleSum n D H H = joint n (crossX n D) (squareX n H) := by
  unfold tripleSum measureX joint twinSet
  refine sum_congr rfl fun p _ => ?_
  rw [threeTerms,crossX,squareX,signedValue,baseValue]
  ring

lemma triple_cross (hn : 4096 ≤ n) (D H : ℕ) :
    tripleSum n D H (8*standard n) = joint n (crossX n D) (crossX n H) := by
  unfold tripleSum measureX joint twinSet
  refine sum_congr rfl fun p hp => ?_
  have hm := (tunedInfo hn (full n) hp).2.2.2.1
  have hh : log (n-p:ℕ) ≠ 0 := by linarith
  rw [threeTerms,crossX,crossX,signedValue,baseValue,lean_ratio hm (standard n) (8*standard n),
    full_profile]
  field_simp

def duoBase (n D H : ℕ) := joint n (squareX n D) (squareX n H)
def duoBill (n D H : ℕ) :=
  ∑ p ∈ twinEdge n D H, lapseX n D p * lapseX n H (n-p)

lemma duo_identity (hn : 4096 ≤ n) (hd : D ≤ 8*standard n) (hh : H ≤ 8*standard n) :
    duoBase n D H - duoBill n D H =
      tripleSum n D H H + tripleSum n H D D - tripleSum n D H (8*standard n) := by
  rw [duoBase,duoBill,← joint_reduce hn hd hh,joint_algebra,triple_square,triple_square,
    triple_cross hn]

theorem duo_transfer (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |errorAt n (start n) (stop n) - (duoBase n D H - duoBill n D H)| ≤ ε * logUnit n A := by
  filter_upwards [triple_rate g ha A (show 0 < ε/3 by positivity),eventually_ge_atTop 4096]
    with n ht hn ev D hd H hh
  obtain ⟨hq,h1⟩ := standard_upper hn
  have hm : powerAt n α ≤ 8*standard n :=
    (edge_limit (by omega : 1 ≤ n) ha.le le_rfl).trans (by omega)
  have hx := Icc_subset_Icc_right hm hd
  have hy := Icc_subset_Icc_right hm hh
  rw [duo_identity hn (mem_Icc.mp hx).2 (mem_Icc.mp hy).2,abs_le]
  constructor <;> linarith only [abs_le.mp (ht ev D hd H hh H hy),
    abs_le.mp (ht ev H hh D hd D hx),abs_le.mp
      (ht ev D hd H hh _ (mem_Icc.mpr ⟨by omega,le_rfl⟩))]

#print axioms triple_square
#print axioms triple_cross
#print axioms duo_identity
#print axioms duo_transfer

end ZwsAudit.PrimeMark
end
