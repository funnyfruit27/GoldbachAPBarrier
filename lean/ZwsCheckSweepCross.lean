import ZwsCheckSweepProbes

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def fitsBox (n k D E : ℕ) :=
  1 ≤ D ∧ 1 ≤ E ∧ D*E*(cut n k)^4 ≤ standard n

lemma fits_high (hB : 1 ≤ cut n k) (h : fitsBox n k D E) :
    D ≤ standard n ∧ E ≤ standard n := by
  have hb : 1 ≤ cut n k ^ 4 := Nat.pow_pos hB
  have he := (Nat.le_mul_of_pos_right _ hb).trans h.2.2
  exact ⟨(Nat.le_mul_of_pos_right _ h.2.1).trans he,
    (Nat.le_mul_of_pos_left _ h.1).trans he⟩

lemma paired_diff (hn : 4096 ≤ n) (hl : 0 < log n) (hB : 1 ≤ cut n k)
    (h : fitsBox n k D E) (hd : distribution n i j k a b ε) :
    |paired n i j a b D E - tally n i j a b| ≤ ε*capacityAt n := by
  have ht : standard n ≤ n := by have hh := standard_upper hn;omega
  obtain ⟨hD,hE⟩ := fits_high hB h
  rw [difference n i j a b h.1 h.2.1]
  exact hd _ _ (box_ok h.2.2) (test_ok hl (hD.trans ht) (hE.trans ht) _)

def pairedEstimate (n i j a b D E : ℕ) :=
  opportunity n a b + paired n i j a b D E

theorem all_rectangles (g : Global) (k : ℕ) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
        ∀ D E, fitsBox n k D E →
        |exactPairs n a b - pairedEstimate n i j a b D E| ≤ ε * capacityAt n := by
  have h2 : 0 < ε/2 := by positivity
  obtain ⟨t1,ht1,h1⟩ := project g k h2
  obtain ⟨t2,_,h3⟩ := Strip.reduce g h2
  refine ⟨max t1 t2,by omega,?_⟩
  intro i hi
  obtain ⟨s1,hs1,h4⟩ := h1 i (by omega)
  obtain ⟨s2,_,h5⟩ := h3 i (by omega)
  refine ⟨max s1 s2,by omega,?_⟩
  intro j hj
  filter_upwards [h4 j (by omega),h5 j (by omega),eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_gt_atTop 0),cut_large k 0 1]
    with n ha hb hn hl hz ev a b hw D E hc
  rw [pow_zero,mul_one] at hz
  have hx := paired_diff hn hl (by exact_mod_cast hz) hc (ha ev a b hw)
  refine (abs_sub_le _ (Strip.estimate n i j a b) _).trans ?_
  have hy := hb ev a b hw
  rw [Strip.estimate,pairedEstimate,add_sub_add_left_eq_sub,abs_sub_comm (tally ..)]
  rw [Strip.estimate] at hy
  exact (add_le_add hy hx).trans_eq (by ring)

#print axioms paired_diff
#print axioms all_rectangles

end ZwsAudit.Sweep
end
