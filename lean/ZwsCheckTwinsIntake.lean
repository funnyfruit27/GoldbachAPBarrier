import ZwsCheckTwinsMatrix

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket}

def shallow (Q : ℕ) (A : Basket) :=
  ∅ ∈ A ∧ (A.erase ∅).card ≤ Nat.sqrt Q ∧
    ∀ S ∈ A.erase ∅, modulus S ∈ Icc 2 (Nat.sqrt Q)

lemma shallow_of_size (hn : 4096 ≤ n) (hi : 20 ≤ i) (ha : FitsAt n i C A) :
    shallow (standard n) A := by
  have hh (S) (hs : S ∈ A) : ∀ q ∈ S, Nat.Prime q :=
    fun q hq => prime_at _ q (ha.region.sub hs hq)
  refine ⟨ha.empty,?_,?_⟩
  · have hu : A.card ≤ (Icc 1 (Nat.sqrt (standard n))).card := by
      refine card_le_card_of_injOn modulus (fun S hs => support hn hi ha hs) ?_
      exact fun S hs T ht he => mod_inj (hh S hs) (hh T ht) he
    rw [Nat.card_Icc] at hu
    have ht := card_le_card (erase_subset ∅ A)
    omega
  intro S hs
  obtain ⟨h1,h2⟩ := mem_erase.mp hs
  have hh' := mem_Icc.mp (support hn hi ha h2)
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr h1
  exact mem_Icc.mpr ⟨(hh S h2 q hq).two_le.trans
    (Nat.le_of_dvd hh'.1 (dvd_prod_of_mem (fun q => q) hq)),hh'.2⟩

lemma on_edge (hh : shallow Q A) (h : Edges n a b Q L T)
    {f : Finset ℕ → ℝ} (hb : ∀ S ∈ A.erase ∅, |f S| ≤ L) :
    |∑ S ∈ A.erase ∅, f S| ≤ (Nat.sqrt Q:ℝ)*envelope n ^ 2 * L := by
  have hl := (abs_nonneg _).trans h.center
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh.2.1).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (env_one n)))) hl

lemma at_corner (hh : shallow Q A) (h : Edges n a b Q L T) :
    |∑ S ∈ A.erase ∅, ∑ V ∈ A.erase ∅, matrix n a b Q S V| ≤ (Q:ℝ)^2*T := by
  have hp : (A.erase ∅).card * (A.erase ∅).card ≤ Q :=
    (Nat.mul_le_mul hh.2.1 hh.2.1).trans (Nat.sqrt_le Q)
  have hv : ∀ S ∈ A.erase ∅, ∀ V ∈ A.erase ∅, |matrix n a b Q S V| ≤ T := by
    intro S hs V ht
    have he := mem_Icc.mp (hh.2.2 S hs)
    have hd := mem_Icc.mp (hh.2.2 V ht)
    rw [matrix_abs]
    exact h.interior _ _ he.1 hd.1 ((Nat.mul_le_mul he.2 hd.2).trans (Nat.sqrt_le Q))
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun S hs =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum (hv S hs)))).trans ?_)
  simp only [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  have h1 : (↑(A.erase ∅).card:ℝ) * (A.erase ∅).card ≤ Q := by exact_mod_cast hp
  exact h1.trans (le_self_pow₀ (by exact_mod_cast h.positive) (by decide))

#print axioms shallow_of_size
#print axioms on_edge
#print axioms at_corner

end ZwsAudit.Twins
end
