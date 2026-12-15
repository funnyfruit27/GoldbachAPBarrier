import ZwsCheckFlipRange
import ZwsCheckFlipSquare
import ZwsCheckCapTriples

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

theorem product_size (hw : Upper n a b) (hε : Real.log 4 ≤ ε * Real.log n)
    (hp : p ∈ samples a b) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (he : n-p = r*s) :
    (1-ε) * Real.log n ≤ Real.log r + Real.log s := by
  have h1 := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have h2 := hw.2
  have h3 := hw.1.large
  have h4 : (n:ℝ) ≤ 4 * ((r:ℝ) * s) := by
    exact_mod_cast (by omega : n ≤ 4*(r*s))
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have h5 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) h4
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hr'.ne' hs'.ne'] at h5
  linarith

theorem shift (hw : Upper n a b) (hε : Real.log 4 ≤ ε * Real.log n)
    (hα : α+1/4 < 1-x-ε) (hr : r ∈ factorsAt n t x)
    (hp : p ∈ twinSet n a b r 0) :
    (n-p)/r ∈ pairs n a b (floorCut n α) r ∧
    n-r*((n-p)/r) = p ∧ (1-x-ε)*logWeight p ≤ Real.log ((n-p)/r:ℕ) := by
  obtain ⟨hp',s,hs,hsp,he⟩ := mem_filter.mp hp
  obtain ⟨hr',_,hrx,_⟩ := in_factors.mp hr
  have hpn := (Hinge.inside hw.1 hp').2.2.2
  have hn : (0:ℝ)<n := by exact_mod_cast (by have := hw.1.large;omega : 0<n)
  have hl : 0 < Real.log n := by linarith only [hw.1.high]
  have h1 := Real.log_le_log (by exact_mod_cast hr'.pos) hrx
  rw [Real.log_rpow hn] at h1
  have h2 := product_size hw hε hp' hr'.pos hs.pos he
  have h3 : (1-x-ε)*Real.log n ≤ Real.log s := by linarith
  have h4 := (mul_lt_mul_of_pos_right hα hl).trans_le h3
  rw [← Real.log_rpow hn] at h4
  have h5 := (Real.log_lt_log_iff (by positivity) (by exact_mod_cast hs.pos)).mp h4
  have h6 : floorCut n α < s := (Nat.floor_lt (by positivity)).mpr h5
  have h7 : n-r*s = p := by rw [← he,Nat.sub_sub_self hpn]
  have h8 : s ∈ zone n a b (floorCut n α) r := by
    rw [in_zone hw.1 hr'.pos,h7]
    exact ⟨h6,by omega,(mem_filter.mp hp').1⟩
  rw [he,Nat.mul_div_cancel_left _ hr'.pos]
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h8,?_⟩,hs,?_⟩,h7,?_⟩
  · rw [h7];exact sample_good hw.1 hp'
  · rw [h7];exact (mem_filter.mp hp').2
  rcases le_or_gt (1-x-ε) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (log_weight_nn hw.1 hp')).trans
      (Real.log_natCast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log
    (by exact_mod_cast (mem_filter.mp hp').2.pos) (Nat.cast_le.mpr hpn)) h.le).trans h3

theorem transfer (hw : Upper n a b) (hε : Real.log 4 ≤ ε * Real.log n)
    (hα : α+1/4 < 1-x-ε) (hr : r ∈ factorsAt n t x) :
    (1-x-ε) * Cap.row n a b r 0 ≤ sumPr n a b (floorCut n α) r := by
  let f (p : ℕ) := (n-p)/r
  have h := fun p (hp : p ∈ twinSet n a b r 0) => shift hw hε hα hr hp
  have hi : Set.InjOn f ↑(twinSet n a b r 0) := by
    intro p hp q hq he
    exact (h p hp).2.1.symm.trans ((congrArg (fun s => n-r*s) he).trans (h q hq).2.1)
  have hu : (twinSet n a b r 0).image f ⊆ pairs n a b (floorCut n α) r := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact (h p hp).1
  rw [Cap.row,mul_sum,sumPr]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun s _ _ => Real.log_natCast_nonneg _))
  rw [sum_image hi]
  exact sum_le_sum fun p hp => (h p hp).2.2

#print axioms transfer

end ZwsAudit.Flip
end
