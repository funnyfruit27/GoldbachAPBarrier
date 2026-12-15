import ZwsCheckZeroRegion
import ZwsCheckZeroMask
import ZwsCheckZeroKernel

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def GoodTheta (K : ℝ) : Prop :=
  ∀ {n j q r : ℕ}, 1 ≤ Real.log n → 2 ≤ j → j ≤ n → 1 ≤ q → q ≤ n →
    r.Coprime q → |thetaAP j q r - (j:ℝ)/q.totient| ≤ K * apErr n

theorem solve (hn : d.Coprime n) (hr : d.Coprime r) :
    ∃ c : ℕ, c.Coprime d ∧ ∀ s, r*s ≡ n [MOD d] ↔ s ≡ c [MOD d] := by
  obtain ⟨j,hj,hk⟩ := Nat.chineseRemainder hr n 0
  obtain ⟨c,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hk
  have hx : (r*c).Coprime d := by
    change (r*c).gcd d = 1
    rw [hj.gcd_eq]; exact hn.symm
  refine ⟨c,(Nat.coprime_mul_iff_left.mp hx).2,fun s => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact Nat.ModEq.cancel_left_of_coprime hr (h.trans hj.symm)
  · exact (h.mul_left r).trans hj

theorem on_support (hp : r*s ≤ n) (hr : r.Coprime n) :
    (n-r*s).Coprime n ↔ s.Coprime n := by
  have he : (n-r*s).Coprime n ↔ (r*s).Coprime n := by
    refine ⟨fun h => ?_,fun h => complement_good h hp⟩
    simpa only [Nat.sub_sub_self hp] using complement_good h (Nat.sub_le _ _)
  rw [he,Nat.coprime_mul_iff_left,and_iff_right hr]

theorem bad_slope (hw : Window n a b) (hr : 1 ≤ r) (hs : s ∈ zone n a b u r)
    (hbad : ¬ d.Coprime (n*r)) : bit n (n-r*s) d = 0 := by
  obtain ⟨_,h1,h2⟩ := (in_zone hw hr).mp hs
  refine ite_eq_right fun h => ?_
  have hx : (n-r*s).Coprime (r*s) := by
    simpa only [Nat.sub_sub_self h1] using
      (Nat.coprime_sub_self_right (Nat.sub_le n (r*s))).mpr h.1
  exact hbad (Nat.coprime_mul_iff_right.mpr ⟨h.1.of_dvd_left h.2,
    ((Nat.coprime_mul_iff_right.mp hx).1).of_dvd_left h.2⟩)

def seqSet (i j c d : ℕ) :=
  (Ioc i j).filter fun s => s.Prime ∧ s ≡ c [MOD d]

theorem seq_eq (hi : i ≤ j) (c d : ℕ) :
    (∑ s ∈ seqSet i j c d, Real.log s) = thetaAP j d c - thetaAP i d c := by
  have hs : seqSet 0 i c d ⊆ seqSet 0 j c d :=
    filter_subset_filter _ (Ioc_subset_Ioc le_rfl hi)
  have he : seqSet i j c d = seqSet 0 j c d \ seqSet 0 i c d := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [seqSet,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨⟨⟨by omega,hb⟩,hc⟩,fun h => ha.not_ge h.1.2⟩
    · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
      exact ⟨⟨lt_of_not_ge fun h => hd ⟨⟨ha,h⟩,hc⟩,hb⟩,hc⟩
  rw [he,sum_sdiff_eq_sub hs,thetaAP_eq_sum_Ioc,thetaAP_eq_sum_Ioc,
    Nat.floor_natCast,Nat.floor_natCast]
  rfl

theorem seq_bound (h : GoodTheta K) (hl : 1 ≤ Real.log m)
    (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ m) (hd : 1 ≤ d) (hm : d ≤ m)
    (hc : q.Coprime d) :
    |(∑ s ∈ seqSet i j q d, Real.log s) - (((Ioc i j).card:ℝ)/d.totient)| ≤ 2*K*apErr m := by
  rw [seq_eq hij,Nat.card_Ioc,Nat.cast_sub hij,sub_div,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (h hl (hi.trans hij) hj hd hm hc)
    (h hl hi (hij.trans hj) hd hm hc)).trans (le_of_eq (by ring)))

#print axioms solve
#print axioms on_support
#print axioms bad_slope
#print axioms seq_bound

end ZwsAudit.Zero
end
