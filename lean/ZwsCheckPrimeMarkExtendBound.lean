import ZwsCheckPrimeMarkExtendIdentity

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

def powerAt (n : ℕ) (α : ℝ) := ⌊(n:ℝ)^α⌋₊

lemma power_one (hn : 1 ≤ n) (ha : 0 ≤ α) : 1 ≤ powerAt n α :=
  Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn) ha)

lemma few_atoms (hn : 1 < n) (hp : 0 < p) (ht : p ≤ n) (hx : 1 < (j+1:ℝ)*α) :
    (bigAtoms (powerAt n α) p).card ≤ j := by
  have hl : (0:ℝ) < log n := Real.log_pos (by exact_mod_cast hn)
  have ha : (0:ℝ) < α := by
    by_contra! hu
    have hg := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (j+1:ℝ)) hu
    linarith
  let S := bigAtoms (powerAt n α) p
  have hg : (S.card:ℝ) * (α*log n) ≤ log n := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) ((Sieve.log_dvd hp (filter_subset ..)).trans
      (log_order ht))
    intro q hq
    have he := (mem_filter.mp hq).2
    have hw : (n:ℝ)^α < q := (Nat.lt_floor_add_one _).trans_le (by
      exact_mod_cast (show powerAt n α + 1 ≤ q from he))
    have hu := Real.log_le_log (by positivity : (0:ℝ) < (n:ℝ)^α) hw.le
    rw [Real.log_rpow (by positivity)] at hu
    exact hu
  by_contra! h
  have hv : (j:ℝ)+1 ≤ S.card := by exact_mod_cast (show j+1 ≤ S.card from h)
  have hb := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ α*log n)
  linarith only [hg,hb,mul_lt_mul_of_pos_right hx hl]

lemma large_pair_formula (n D E p : ℕ) :
    largeFactorTerm n D E p =
      ∑ v ∈ bigAtoms D p ×ˢ bigAtoms E (n-p),
        (log v.1 * log v.2) * Tune.profile (standard n) p / log p := by
  rw [← sum_div,← sum_mul,sum_product]
  simp only [largeFactorTerm,upperLog,← mul_sum,← sum_mul]

lemma four_two (hn : 4096 ≤ n) (hw : Piece n a b) (hp : p ∈ tunedSet n a b)
    (ha : 1/5 < α) (hb : 1/3 < β) :
    (bigAtoms (powerAt n α) p).card ≤ 4 ∧ (bigAtoms (powerAt n β) (n-p)).card ≤ 2 ∧
    (bigAtoms (powerAt n α) p ×ˢ bigAtoms (powerAt n β) (n-p)).card ≤ 8 := by
  obtain ⟨hl,hr,_⟩ := tunedInfo hn hw hp
  have h1 : 1 < n := by omega
  have h2 := few_atoms (j:=4) (α:=α) h1 hl hr.le (by norm_num;linarith)
  have h3 := few_atoms (j:=2) (α:=β) h1 (Nat.sub_pos_of_lt hr) (Nat.sub_le ..)
    (by norm_num;linarith)
  exact ⟨h2,h3,by rw [card_product];exact Nat.mul_le_mul h2 h3⟩

#print axioms power_one
#print axioms few_atoms
#print axioms large_pair_formula
#print axioms four_two

end ZwsAudit.PrimeMark
end
