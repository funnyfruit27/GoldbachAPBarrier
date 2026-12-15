import ZwsCheckPrimeMarkTwo

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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

lemma many_factors (hp : 0 < p) (hf : Squarefree p) (hq : 1 ≤ Q)
    (hu : Q^3 < p) (hm : 3 ≤ (marked Q p).card) : 4 ≤ num p := by
  by_contra! hl
  have he : marked Q p = p.primeFactors :=
    Finset.eq_of_subset_of_card_le (filter_subset ..) ((show num p ≤ 3 from by omega).trans hm)
  have hh : p ≤ Q^num p := by
    have ht (r : ℕ) (hr : r ∈ p.primeFactors) : r ≤ Q :=
      ((small_mem hp).mp (show r ∈ marked Q p by rw [he];exact hr)).2.2
    have hx : (∏ r ∈ p.primeFactors, r) ≤ (∏ _r ∈ p.primeFactors, Q) :=
      Finset.prod_le_prod ht
    simpa only [Nat.prod_primeFactors_of_squarefree hf,Finset.prod_const,num] using hx
  exact hu.not_ge (hh.trans (Nat.pow_le_pow_right hq (by omega : num p ≤ 3)))

def core (n D p : ℕ) : Prop := 2 ≤ (marked D p).card ∧ 0 < plain (standard n) p

lemma shape (hn : 4096 ≤ n) (hD : D ≤ standard n) (hw : Piece n a b)
    (hp : p ∈ kept n i j a b) (hh : core n D p) :
    3 ≤ (marked (standard n) p).card ∧ 4 ≤ num p := by
  have hv : node n i p := node_at hw hp false
  have ht := three_small hv.1 hv.2.2.2.1 (hh.1.trans (card_le_card (marked_mono hD p))) hh.2
  have h1 : (standard n)^4 ≤ n := by rw [std_cut];exact (brackets n 2).1
  have h2 : 4 < standard n := by
    rw [std_cut]
    by_contra! h
    have hx := (brackets n 2).2.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)
    norm_num at hx
    omega
  refine ⟨ht,many_factors hv.1 hv.2.2.2.1 (by omega) ?_ ht⟩
  by_contra! h
  have hh1 := Nat.mul_lt_mul_of_pos_left h2 (by positivity : 0 < (standard n)^3)
  rw [← pow_succ,show 3+1=(4:ℕ) by rfl] at hh1
  have hh2 := Nat.mul_le_mul_right 4 h
  have hh3 := hv.2.2.1
  omega

#print axioms many_factors
#print axioms shape

end ZwsAudit.PrimeMark
end
