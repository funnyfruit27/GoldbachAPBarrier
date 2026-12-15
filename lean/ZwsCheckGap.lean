import ZwsCheckDiag

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! For the original parameters the quadratic coefficient vanishes.
This uses the actual sign of the product of the two Selberg waves. -/

theorem low_left {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u)
    (hn : l ≠ []) (h : l.length ≤ 3) (hs : l.length = 3 → 4/5 ≤ l.sum) :
    Low l a b := by
  have ab : a ≤ b := by norm_num [a,b,gap]
  match l with
  | [] => contradiction
  | [x] => exact low_one (hl x (by simp)) a_pos.le ab
  | [x,y] => exact low_two (hl x (by simp)) (hl y (by simp)) a_pos.le ab
  | [x,y,z] =>
    have v := hs rfl
    simp only [List.sum_cons, List.sum_nil, add_zero] at v
    apply low_three (hl x (by simp)) (hl y (by simp)) (hl z (by simp)) a_pos.le ab
    linarith [show 2*b ≤ 4/5 by norm_num [b,gap]]
  | _::_::_::_::_ => simp only [List.length_cons] at h; omega

theorem left_nonneg (n : 1024 ≤ N) (h : m ∈ center N)
    (u : m.primeFactorsList.length ≤ 3) : 0 ≤ (reflectedWaves N).F m := by
  have m₀ := center_gt_one (by omega) h
  have e₁ := low_left (lengths_nonneg (N:=N) (m:=m)) (lengths_ne_nil m₀)
    ((lengths_size N m).trans u) (by
      intro g
      rw [length_full m₀ (by omega)]
      exact center_log n h)
  change 0 ≤ A (lengths N m)*B (lengths N m)
  rw [AB]
  exact div_nonneg (mul_nonneg e₁.1 e₁.2.1) a_pos.le

theorem zero_right
    (u : m.primeFactorsList.length ≤ 2)
    (v : (N-m).primeFactorsList.length ≤ 3) (w : ¬(N-m).Prime) :
    rawReflectedTerm N m = 0 := by
  have a₂ : ¬ 3 ≤ m.primeFactorsList.length := by omega
  have a₃ : ¬ 4 ≤ (N-m).primeFactorsList.length := by omega
  have l : (reflectedWaves N).h m = 0 := by
    simp [WaveData.h,WaveData.ratio,a₂,response]
  simp [rawReflectedTerm,score,primeWeight,w,WaveData.G,WaveData.G₂,l,
    WaveData.defect,WaveData.highCost,a₃]

theorem triple_prime (n : 1024 ≤ N) (h : m ∈ center N)
    (u : m.primeFactorsList.length = 3) (v : (N-m).Prime) :
    rawReflectedTerm N m = 0 := by
  have a₁ : ¬ Partner m := mt (partner_iff_length (center_gt_one (by omega) h)).mp (by omega)
  have a₂ := prime_iff_length.mp v
  have l : (reflectedWaves N).J m = 0 :=
    by rw [WaveData.J,ite_eq_right a₁,max_eq_right (neg_nonpos.mpr (left_nonneg n h u.le))]
  have z := (reflected_bounds n).pointwise_returns (by omega) h
  simp only [partnerWeight,ite_eq_right a₁,zero_mul,mul_zero,WaveData.layer,
    WaveData.highSquare,a₂,show ¬(1:ℕ)=2 by decide,show ¬(1:ℕ)=3 by decide,
    show ¬4≤(1:ℕ) by decide,ite_false,l,add_zero] at z
  exact z.symm

theorem quadratic_zero (n : 1024 ≤ N) (h : m ∈ center N)
    (u : excessDegree N m = 2) : rawReflectedTerm N m = 0 := by
  have e₁ := degree_sum n h
  have a₁ := List.length_pos_iff.mpr
    ((Nat.primeFactorsList_ne_nil m).mpr (center_gt_one (by omega) h))
  have a₂ := List.length_pos_iff.mpr
    ((Nat.primeFactorsList_ne_nil (N-m)).mpr (center_gt_one (by omega) (reflect_center h)))
  by_cases w : (N-m).Prime
  · have v := prime_iff_length.mp w
    exact triple_prime n h (by omega) w
  have v := mt prime_iff_length.mpr w
  exact zero_right (by omega) (by omega) w

#print axioms left_nonneg
#print axioms triple_prime
#print axioms quadratic_zero

end ZwsAudit.Nine
end
