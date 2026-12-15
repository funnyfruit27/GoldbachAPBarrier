import ZwsCheckStripMax

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def jumps (Q R p : ℕ) : Prop :=
  ∃ d r : ℕ, 1 < d ∧ Nat.Prime r ∧ ¬ r ∣ d ∧ d*r ∣ p ∧
    d*R ≤ Q ∧ r*R ≤ Q ∧ Q*R < d*r ∧
    ∀ a ∈ p.divisors, a ≤ Q → a ≤ d

lemma crossing (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hp : 0 < p) (hs : Squarefree p)
    (hg : separated Q R p) (hl : plain Q p < 0) : jumps Q R p := by
  have ht : (eligible Q p).Nonempty :=
    ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩,hQ⟩⟩
  let d := (eligible Q p).max' ht
  have hd : d ∈ eligible Q p := max'_mem _ ht
  have hmax : ∀ a ∈ p.divisors, a ≤ Q → a ≤ d :=
    fun a ha hx => le_max' _ _ (mem_filter.mpr ⟨ha,hx⟩)
  have hc : ¬ ∀ r ∈ eligible Q p, Nat.Prime r → r ∣ d :=
    fun ha => hl.not_ge (no_loss hp hd hs ha)
  push Not at hc
  obtain ⟨r,hr,hs1,hs2⟩ := hc
  obtain ⟨hd1,hd2⟩ := mem_filter.mp hd
  obtain ⟨hr1,hr2⟩ := mem_filter.mp hr
  have hm := hmax r hr1 hr2
  have hd3 := (hs1.coprime_iff_not_dvd.mpr hs2).symm.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hr1)
  have hx := Nat.le_mul_of_pos_right Q hR
  refine ⟨d,r,hs1.one_lt.trans_le hm,hs1,hs2,hd3,hg d hd1 (hd2.trans hx),
    hg r hr1 (hr2.trans hx),?_,hmax⟩
  by_contra! h
  have h0 := Nat.mem_divisors.mpr ⟨hd3,hp.ne'⟩
  have he : d*r ≤ Q := (Nat.le_mul_of_pos_right _ hR).trans (hg _ h0 h)
  exact (lt_mul_of_one_lt_right (Nat.pos_of_mem_divisors hd1) hs1.one_lt).not_ge (hmax _ h0 he)

#print axioms crossing

end ZwsAudit.Strip
end
