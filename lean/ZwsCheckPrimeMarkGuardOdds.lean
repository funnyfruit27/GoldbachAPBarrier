import ZwsCheckPrimeMarkGuardPrice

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

variable {P : Finset ℕ} {f : ℕ → ℝ}
def guardOdds (f : ℕ → ℝ) (D : Finset ℕ) := ∏ p ∈ D, f p / (1-f p)

def guardFamily (P : Finset ℕ) (R : ℕ) :=
  P.powerset.filter (fun D => modulus D ≤ R)

def guardHeight (P : Finset ℕ) (f : ℕ → ℝ) (R : ℕ) :=
  ∑ D ∈ guardFamily P R, guardOdds f D

lemma odds_nonneg (h : saneHit P f) (hD : U ⊆ P) : 0 ≤ guardOdds f U :=
  prod_nonneg fun _ hp => div_nonneg (h _ (hD hp)).1 (sub_nonneg.mpr (h _ (hD hp)).2)

lemma height_one (h : saneHit P f) (hr : 1 ≤ R) : 1 ≤ guardHeight P f R := by
  rw [← show guardOdds f ∅ = 1 by simp [guardOdds],guardHeight]
  exact single_le_sum (f:=guardOdds f)
    (fun _ hD => odds_nonneg h (mem_powerset.mp (mem_filter.mp hD).1))
    (mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [modulus] using hr⟩)

lemma hitCDF_height (P : Finset ℕ) (hf : ∀ p ∈ P, f p < 1) (R : ℕ) :
    hitCDF P f R 1 = Sieve.density f P * guardHeight P f R := by
  simp only [hitCDF,one_mul,guardHeight,guardFamily,mul_sum,sum_filter]
  refine sum_congr rfl fun D hD => ?_
  split
  next _ =>
    have hh := mem_powerset.mp hD
    rw [ZwsAudit.Box.law,ZwsAudit.Box.split_bit hh f (fun p => 1-f p),
      Sieve.density,← prod_sdiff hh,guardOdds,mul_assoc,← prod_mul_distrib,mul_comm]
    congr 1
    exact prod_congr rfl fun p hp =>
      (mul_div_cancel₀ _ (sub_pos.mpr (hf _ (hh hp))).ne').symm
  exact (mul_zero _).symm

lemma odds_basic (hS : ∀ p ∈ U, Nat.Prime p) :
    guardOdds basicHit U = Zero.coeff (modulus U) := by
  induction U using Finset.induction_on with
  | empty => simp [guardOdds,modulus]
  | @insert p T hp ih =>
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    have hh := hS p (mem_insert_self _ _)
    have hc : p.Coprime (modulus T) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hh (hT q hq)).mpr (fun e => hp (e.symm ▸ hq))
    have hm : modulus (insert p T) = p * modulus T := prod_insert hp
    rw [hm,Zero.coeff_mul hc,← ih hT,Zero.coeffp hh,guardOdds,prod_insert hp]
    congr 1
    have hv : (1:ℝ) < p := by exact_mod_cast hh.one_lt
    have hn : (p:ℝ) ≠ 0 := by linarith
    rw [basicHit,← one_div,show 1 - 1/(p:ℝ) = (p-1)/(p:ℝ) by field_simp]
    exact div_div_div_cancel_right₀ hn _ _

#print axioms odds_nonneg
#print axioms height_one
#print axioms hitCDF_height
#print axioms odds_basic

end ZwsAudit.PrimeMark
end
