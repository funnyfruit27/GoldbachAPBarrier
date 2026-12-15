import ZwsCheckPositiveMoment

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {P S : Finset ℕ} {J : Finset (Finset ℕ)}

theorem moving_zero (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q < p) : flag p q = 0 :=
  ite_eq_right (fun hd => (Nat.dvd_prime hp |>.mp hd).elim hq.ne_one h.ne)

theorem prime_majorant (hw : Window n a b) (hr : 1 ≤ r) (hs : s ∈ zone n a b u r)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ u ∧ p ≤ a)
    (hb : Sieve.density (forbidden n r s) P ≤ alt J (forbidden n r s)) :
    theta (n-r*s) * theta s ≤ Real.log n ^ 2 * alt J (forbidden n r s) := by
  obtain ⟨hu,hx,hy⟩ := (in_zone hw hr).mp hs
  have ht : 0 ≤ Sieve.density (forbidden n r s) P := prod_nonneg fun p _ =>
    sub_nonneg.mpr (forbidden_range hx p).2
  have he := mul_nonneg (sq_nonneg (Real.log n)) (ht.trans hb)
  by_cases h : s.Prime
  · by_cases hk : (n-r*s).Prime
    · have hm : Sieve.density (forbidden n r s) P = 1 := by
        refine prod_eq_one fun p ht => ?_
        obtain ⟨h1,h2,h3⟩ := hp p ht
        rw [forbidden,moving_zero h h1 (h2.trans_lt hu),
          moving_zero hk h1 (h3.trans_lt (mem_Ioc.mp hy).1),mul_zero,zero_add,sub_zero]
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) (hm.symm.trans_le hb))
      rw [sq]
      exact mul_le_mul ((le_abs_self _).trans (theta_max (Nat.sub_le n (r*s))))
        ((le_abs_self _).trans (theta_max ((zone_limit hs).2.trans (Nat.div_le_self _ _))))
        (theta_nn _) (Real.log_natCast_nonneg _)
    rw [theta,ite_eq_right hk,zero_mul]
    exact he
  rw [show theta s = 0 by simp [theta,h],mul_zero]
  exact he

theorem point_count (hw : Window n a b) (ev : Even n) (hr : 1 ≤ r)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ u ∧ p ≤ a)
    (hx : 0 < x) (hx' : ∀ p ∈ P, ltSum p ≤ x) (hh : survives P r) :
    link n a b u r ≤ Real.log n ^ 2 *
      (width n a b u r * (8 * (base P)^2 * sigma n) + 2 * level x 40 ^ 2) := by
  have h0 : 0 < n := by have := hw.large; omega
  have hp' (p : ℕ) (ht : p ∈ P) := (hp p ht).1
  obtain ⟨h,h1,f,hf⟩ := partition_exists x (P:=P) (fun p ht => ⟨hp' p ht,hx' p ht⟩)
  let J := Sieve.top P f 40
  have h2 : ∀ S ∈ J, S ⊆ P := fun _ ht => mem_powerset.mp (mem_filter.mp ht).1
  have h3 : ∀ S ∈ J, (modulus S:ℝ) ≤ level x 40 := fun _ ht =>
    (level_spec h1 hx.le hp' hf (top_sub _ _ _ ht)).2.2
  have h4 := level_card h1 hx.le hp' hf (top_sub P f 40)
  have h5 := (abs_le.mp (point_error hw hr h2 hp' hh h3 h4 u)).2
  have hm : budget 40 ≤ 1/2 := budget40.trans (by norm_num)
  have ha (p : ℕ) (ht : p ∈ P) := frequency_ineq ev (hp' p ht)
  have hw' := partition_weight (a:=frequency n) hx hf hp' (fun i hi => (ha i hi).2.2)
  have hu := (bracket_error (t':=ltSum) 40 h1 hx.le
    (fun i hi => ⟨(ha i hi).1,(ha i hi).2.1⟩)
    (fun i hi => ⟨prime_log (hp' i hi),(hf i hi).1⟩) hw' hm).2
  have h6 : alt J (frequency n) ≤ 8 * (base P)^2 * sigma n := by
    have hd : 0 ≤ Sieve.density (frequency n) P := prod_nonneg fun p ht =>
      sub_nonneg.mpr ((ha p ht).2.1.trans (by norm_num))
    unfold J
    linarith only [hu,mul_le_mul_of_nonneg_right hm hd, freq_density h0 ev hp']
  have hb (s : ℕ) (hs : s ∈ zone n a b u r) :
      Sieve.density (forbidden n r s) P ≤ alt J (forbidden n r s) := by
    have hq := ((in_zone hw hr).mp hs).2.1
    exact (brackets (t':=ltSum) (P:=P) (b:=f) (a:=forbidden n r s) 40 h1 hx.le
      (fun p ht => ⟨(forbidden_range hq p).1,(forbidden_range hq p).2,
        prime_log (hp' p ht),(hf p ht).1⟩)).2.2.1
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ width n a b u r from Nat.cast_nonneg _)
  unfold link Zero.row
  refine (sum_le_sum fun s hs => prime_majorant hw hr hs hp (hb s hs)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith only [h5,h7]) (sq_nonneg _)

#print axioms prime_majorant
#print axioms point_count

end ZwsAudit.Positive
end
