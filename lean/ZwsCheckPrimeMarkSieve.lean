import ZwsCheckPrimeMarkRemainder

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
open ZwsAudit.Pivot hiding Remaining

theorem net_bound (hr : 0 < R) (hu : beyond z R) (hz : 1 ≤ z)
    (X h : ℕ) (c : Bool) :
    (quadraticSieve (sieveNet z X R) (R*X) h z c).siftedSum ≤
      h * gcdForm (sieveNet z X R) (R*X) / selbergG (goldbachSieve h z) z +
        5*(z:ℝ)^4*(X:ℝ)^6 := by
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hh := selberg_upper_bound_simple (quadraticSieve (sieveNet z X R) (R*X) h z c) hz'
  rw [same_height] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have he : ∑ u ∈ tests z, ∑ v ∈ tests z,
       |(quadraticSieve (sieveNet z X R) (R*X) h z c).rem (u.lcm v)| ≤
      ∑ _u ∈ tests z, ∑ _v ∈ tests z, 5*(z:ℝ)^2*(X:ℝ)^6 :=
    sum_le_sum fun _ hv => sum_le_sum fun _ hw => net_error hr hu hv hw X h c
  refine he.trans ?_
  simp only [sum_const,nsmul_eq_mul]
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (tests_count z)
  refine (mul_le_mul hx (mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ 5*(z:ℝ)^2*(X:ℝ)^6)) (by positivity) (by positivity)).trans_eq ?_
  ring

def boundAt (n X z R : ℕ) :=
  8 * sigma n * n / log z ^ 2 * gcdForm (sieveNet z X R) (R*X) + 5*(z:ℝ)^4*(X:ℝ)^6

theorem half_net (hh : 1 ≤ h) (hz : 4 ≤ z) (hr : 0 < R) (hu1 : beyond z R)
    (hU : U ⊆ stem h) (hs : ∀ p ∈ U, beyond z p ∧ beyond z (2*h-p)) (c : Bool) :
    (∑ p ∈ U, poly (sieveNet z X R) (R*X) (corner c h p)^2) ≤ boundAt (2*h) X z R := by
  have hz1 : (1:ℝ) < z := by exact_mod_cast (by omega : 1 < z)
  have hu : 0 < selbergG (goldbachSieve h z) z := selbergG_pos hz1.le
  have hl := Real.log_pos hz1
  have ht := (harvest (sieveNet z X R) (R*X) c hU hs).trans (net_bound hr hu1 (by omega) X h c)
  refine ht.trans (add_le_add ?_ le_rfl)
  have hp := mul_le_mul_of_nonneg_left (height hh hz) (Nat.cast_nonneg h)
  have hx : (h:ℝ) / selbergG (goldbachSieve h z) z ≤
      8 * sigma (2*h) * ((2*h:ℕ):ℝ) / log z ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hp]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hx (form_nonneg ..)

theorem upper_net (hh : 1 ≤ h) (hz : 4 ≤ z) (hr : 0 < R) (hu1 : beyond z R)
    (hU : U ⊆ Ioo h (2*h)) (hs : ∀ p ∈ U, beyond z p ∧ beyond z (2*h-p))
    :
    (∑ p ∈ U, poly (sieveNet z X R) (R*X) p ^ 2) ≤ boundAt (2*h) X z R := by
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
  refine le_trans ?_ (half_net hh hz hr hu1 hx ha true)
  unfold W
  rw [sum_image hu]
  refine sum_le_sum fun p hp => ?_
  simp only [corner,ite_true,he p hp,le_refl]

theorem full_net (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hr : 0 < R) (hu1 : beyond z R)
    (hg : ∀ p ∈ U, Twins.both n z p) :
    ∑ p ∈ U, poly (sieveNet z X R) (R*X) p ^ 2 ≤ 2*boundAt n X z R := by
  obtain ⟨h,he⟩ := ev
  rw [← two_mul] at he
  subst n
  have hh : 1 ≤ h := by omega
  rw [← sum_filter_add_sum_filter_not U (fun p => p ≤ h),two_mul (boundAt ..)]
  apply add_le_add
  · refine half_net hh hz hr hu1 ?_ ?_ false
    · intro p hp
      obtain ⟨hv,hr⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(hg p hv).1,hr⟩
    exact fun _ hp => (hg _ (mem_filter.mp hp).1).2.2
  refine upper_net hh hz hr hu1 ?_ (fun _ hp => (hg _ (mem_filter.mp hp).1).2.2)
  intro p hp
  obtain ⟨hv,hr⟩ := mem_filter.mp hp
  exact mem_Ioo.mpr ⟨lt_of_not_ge hr,(hg p hv).2.1⟩

#print axioms net_bound
#print axioms half_net
#print axioms upper_net
#print axioms full_net

end ZwsAudit.PrimeMark
end
