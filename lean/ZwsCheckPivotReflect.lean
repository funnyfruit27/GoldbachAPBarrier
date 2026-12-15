import ZwsCheckPivotHarvest

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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

theorem upper_sieve (hh : 1 ≤ h) (hz : 4 ≤ z) (hq : Q ≤ 2*h)
    (hU : U ⊆ Ioo h (2*h)) (hs : ∀ p ∈ U, beyond z p ∧ beyond z (2*h-p))
    (b : Bool) :
    (∑ p ∈ U, poly (coefAt z b) Q p ^ 2) ≤ halfFee (2*h) Q z b := by
  let W := U.image (fun p => 2*h-p)
  have hu : Set.InjOn (fun p : ℕ => 2*h-p) U := by
    intro p hp q hq he
    change 2*h-p = 2*h-q at he
    have h1 := mem_Ioo.mp (hU hp)
    have h2 := mem_Ioo.mp (hU hq)
    omega
  have hx : W ⊆ stem h := by
    intro x h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_Ioo.mp (hU hp)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have he (p : ℕ) (hp : p ∈ U) : 2*h-(2*h-p) = p :=
    Nat.sub_sub_self (mem_Ioo.mp (hU hp)).2.le
  have ha (x : ℕ) (hx : x ∈ W) : beyond z x ∧ beyond z (2*h-x) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [he p hp]
    exact (hs p hp).symm
  refine le_trans ?_ (half_sieve hh hz hq hx ha b true)
  unfold W
  rw [sum_image hu]
  refine sum_le_sum fun p hp => ?_
  simp only [corner,ite_true,he p hp,le_refl]

theorem all_sieve (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hq : Q ≤ n)
    (hg : ∀ p ∈ U, Twins.both n z p) (b : Bool) :
    ∑ p ∈ U, poly (coefAt z b) Q p ^ 2 ≤ 2*halfFee n Q z b := by
  obtain ⟨h,he⟩ := ev
  rw [← two_mul] at he
  subst n
  have hh : 1 ≤ h := by omega
  rw [← sum_filter_add_sum_filter_not U (fun p => p ≤ h),two_mul (halfFee ..)]
  apply add_le_add
  · refine half_sieve hh hz hq ?_ ?_ b false
    · intro p hp
      obtain ⟨hv,hr⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(hg p hv).1,hr⟩
    exact fun _ hp => (hg _ (mem_filter.mp hp).1).2.2
  refine upper_sieve hh hz hq ?_ (fun _ hp => (hg _ (mem_filter.mp hp).1).2.2) b
  intro p hp
  obtain ⟨hv,hr⟩ := mem_filter.mp hp
  exact mem_Ioo.mpr ⟨lt_of_not_ge hr,(hg p hv).2.1⟩

#print axioms upper_sieve
#print axioms all_sieve

end ZwsAudit.Pivot
end
