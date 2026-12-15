import ZwsCheckPrimeMarkGuardCDFStep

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

variable {P : Finset ℕ} {f g : ℕ → ℝ}

def guardPrice (t p : ℕ) := if p ≤ t then (0:ℝ) else (↑(p-1):ℝ)⁻¹ - (p:ℝ)⁻¹
def forcedProd (t : ℕ) (P : Finset ℕ) := ∏ p ∈ P, if p ≤ t then p else 1

lemma hitCDF_compare (hP : ∀ p ∈ P, p.Prime) (hf : saneHit P f) (hg : saneHit P g)
    (hu : ∀ p ∈ P, t < p → f p ≤ g p + guardPrice t p) (z a : ℕ) :
    hitCDF P g z (a*forcedProd t P) ≤ hitCDF P f z a + ∑ p ∈ P, guardPrice t p := by
  induction P using Finset.induction_on generalizing a with
  | empty => simp [forcedProd,hitCDF_base]
  | @insert p U hp ih =>
    have hq := hP p (mem_insert_self ..)
    have hp' := hq.two_le
    have hF := hf.mono (subset_insert p U)
    have hG := hg.mono (subset_insert p U)
    have h1 := hf p (mem_insert_self ..)
    have h2 := hg p (mem_insert_self ..)
    have h := ih (fun q hq => hP q (mem_insert_of_mem hq)) hF hG
      (fun q hq => hu q (mem_insert_of_mem hq))
    have hm := hitCDF_mono hF (show a ≤ a*p from Nat.le_mul_of_pos_right a hq.pos) z
    rw [hitCDF_step hp,hitCDF_step hp,sum_insert hp,forcedProd,prod_insert hp]
    by_cases ht : p ≤ t
    · rw [ite_eq_left ht,← mul_assoc,show guardPrice t p = 0 by exact ite_eq_left ht,zero_add]
      exact cdf_force_step h1 h2 (h (a*p)) (hitCDF_mono hG (Nat.le_mul_of_pos_right _ hq.pos) z) hm
    rw [ite_eq_right ht,one_mul,
      show a*(∏ q ∈ U, if q ≤ t then q else 1)*p = a*p*forcedProd t U by unfold forcedProd;ring]
    have hn : 0 ≤ guardPrice t p := by
      rw [guardPrice,ite_eq_right ht,sub_nonneg]
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le p 1)
    exact cdf_cheap_step h2 hn (hu _ (mem_insert_self ..) (not_le.mp ht)) (h a) (h (a*p))
      (hitCDF_bounds hF z a).2 (hitCDF_bounds hF z (a*p)).1 hm

#print axioms hitCDF_compare

end ZwsAudit.PrimeMark
end
