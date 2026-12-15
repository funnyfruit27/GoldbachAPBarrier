import ZwsCheckSweepMatrix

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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def words (z D : ℕ) := (Icc 1 D).filter (fun d => Squarefree d ∧ beyond z d)

def box (z D E : ℕ) :=
  (words z D ×ˢ words z E).erase (1,1)

lemma box_ok (h : D*E*(cut n k)^4 ≤ standard n) :
    Allowed n i k (box (cut n i) D E) := by
  have hc (x : ℕ) : (words (cut n i) x).card ≤ x := by
    have hh := card_le_card (show words (cut n i) x ⊆ Icc 1 x from filter_subset ..)
    rw [Nat.card_Icc] at hh
    omega
  constructor
  · have hx := card_le_card (erase_subset (1,1) (words (cut n i) D ×ˢ words (cut n i) E))
    rw [card_product] at hx
    exact (Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul (hc _) (hc _)))).trans h
  · rintro ⟨e,d⟩ hv
    obtain ⟨hu,hs⟩ := mem_erase.mp hv
    obtain ⟨ha,hb⟩ := mem_product.mp hs
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp ha
    obtain ⟨h4,h5,h6⟩ := mem_filter.mp hb
    refine ⟨h2,h5,h3,h6,?_⟩
    have he : 1 ≤ e := (mem_Icc.mp h1).1
    have hd : 1 ≤ d := (mem_Icc.mp h4).1
    change 1 < e*d
    have hh : e ≠ 1 ∨ d ≠ 1 := by
      by_contra! hp
      exact hu (Prod.ext hp.1 hp.2)
    rcases hh with hl|hr
    · exact lt_of_lt_of_le (by omega : 1<e) (Nat.le_mul_of_pos_right _ hd)
    exact lt_of_lt_of_le (by omega : 1<d) (Nat.le_mul_of_pos_left _ he)
  · intro v hv
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_erase.mp hv).2
    have h1 := (mem_Icc.mp (mem_filter.mp ha).1).2
    have h2 := (mem_Icc.mp (mem_filter.mp hb).1).2
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)).trans h

lemma words_one (z : ℕ) (hD : 1 ≤ D) : 1 ∈ words z D :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hD⟩,squarefree_one,
    fun _ hp hd => (hp.not_dvd_one hd).elim⟩

#print axioms box_ok

end ZwsAudit.Sweep
end
