import ZwsCheckPrimeMarkExtendExponent
import ZwsCheckPrimeMarkExtendAtoms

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

lemma Extended.below (hk : Extended n D E K) (hn : 4096 ≤ n) :
    D ≤ n ∧ E ≤ n := by
  have hh := (standard_upper hn).1
  have hu := standard_square (by decide : 2 ≤ 2) n
  rw [← std_cut,← sq] at hu
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.pow_pos hk.1)).trans (hk.2.1.trans (by omega)),
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk.1)).trans (hk.2.2.trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hu))⟩

theorem rectangular_rate (g : Global) (k A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E, Extended n D E (cut n k) →
    ∀ (l r : Bool) F, F ⊆ focusBox D E →
      broadBound n (markedPart l r F n) (ε * logUnit n A) := by
  filter_upwards [wide_rectangle g k (A+2) (half_pos he),eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hh hn hl ev D E hg l r F hF a b hw
  obtain ⟨hd,hv⟩ := hg.below hn
  have hu : broadBound n (boxWeight n D E (atomWeight l r F)) (ε/2 * logUnit n A) := by
    intro i j hi
    refine (box_term (rectangular_limit hd hv hl l r F) i j).trans
      ((mul_le_mul_of_nonneg_left (hh ev D E hg i j hi) (sq_nonneg _)).trans_eq ?_)
    have hp := zero_lt_one.trans_le hl
    rw [logUnit,logUnit,pow_add]
    field_simp
  have hm := normBound hu l r a b hw
  rw [show 2*(ε/2 * logUnit n A) = ε*logUnit n A by ring] at hm
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) hm
  intro p hp
  obtain ⟨hl,hr,_⟩ := tunedInfo hn hw hp
  simp only [boxWeight,markedPart,rectangular_at hl hr hF]

def largeFactorTerm (n D E p : ℕ) :=
  upperLog D p * upperLog E (n-p) * Tune.profile (standard n) p / log p

def largeFactorSum (n a b D E : ℕ) :=
  ∑ p ∈ tunedSet n a b, largeFactorTerm n D E p

lemma large_split (hn : 4096 ≤ n) (hw : Piece n a b) (hp : p ∈ tunedSet n a b)
    (D E : ℕ) : largeFactorTerm n D E p =
      signedValue n p - markedPart true false (focusBox D 1) n p -
        markedPart false true (focusBox 1 E) n p +
        markedPart true true (focusBox D E) n p := by
  obtain ⟨_,_,hl,hr,ha,hb⟩ := tunedInfo hn hw hp
  have hv := zero_lt_one.trans_le hl
  have hu := zero_lt_one.trans_le hr
  simp only [largeFactorTerm,log_split ha,log_split hb,markedPart,box_left,box_right,
    box_both,normAtom,invLog,ite_true,Bool.false_eq_true,ite_false,max_eq_right hl,
    max_eq_right hr,signedValue,baseValue]
  field_simp
  ring

#print axioms Extended
#print axioms rectangular_rate
#print axioms large_split

end ZwsAudit.PrimeMark
end
