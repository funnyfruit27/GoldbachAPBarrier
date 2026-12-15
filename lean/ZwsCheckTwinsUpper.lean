import ZwsCheckTwinsLower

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
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma upper_half (hh : 1 ≤ h) (hz : 4 ≤ z) (hm : 1 ≤ m) (hr : beyond z m)
    (hU : U ⊆ Ioo h (2*h))
    (ha : ∀ p ∈ U, p ≡ c [MOD m]) (hs : ∀ p ∈ U, beyond z p ∧ beyond z (2*h-p))
    (hc : c < m) :
    (U.card:ℝ) ≤ rate (2*h) z m / 2 := by
  have hu : Set.InjOn (fun p : ℕ => 2*h-p) U := by
    intro p hp q hq he
    change 2*h-p = 2*h-q at he
    have h1 := mem_Ioo.mp (hU hp)
    have h2 := mem_Ioo.mp (hU hq)
    omega
  rw [← card_image_of_injOn hu]
  refine half_window (c:=2*h + (m-c)) hh hz hm hr ?_ ?_
  · intro r hr'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr'
    obtain ⟨ha',hb⟩ := mem_Ioo.mp (hU hp)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,by omega⟩,?_⟩
    · omega
    have hi := (ha p hp).add_right (m-c)
    rw [Nat.add_sub_of_le hc.le] at hi
    have hj := hi.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m))
    have hk := hj.add_left (2*h-p)
    rw [← add_assoc,Nat.sub_add_cancel hb.le,add_zero] at hk
    exact hk.symm
  intro r hr'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr'
  rw [Nat.sub_sub_self (mem_Ioo.mp (hU hp)).2.le]
  exact (hs p hp).symm

#print axioms upper_half

end ZwsAudit.Twins
end
