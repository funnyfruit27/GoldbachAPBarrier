import ZwsCheckDeck
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMajorArcs
/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMajorArcs (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Local adaptation of the platform version at 49ca6da4d784375fd8d1b5425b01e4de4047b2f2.
The full singular integral counts the truncated row at every frequency.
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
namespace ZwsAudit.Windows

theorem segment_half (N n : ℕ) :
    binarySingularIntegral N n (1/2) = ((segment n N).card:ℂ) := by
  have hmain (x : ℝ) : mainExpSum N x = expSum (fun _ => 1) (Icc 1 N) x := by
    simp [mainExpSum,expSum]
  have h := integral_expSum_mul_expSum_mul_e_neg_shift
    (fun _ => 1) (fun _ => 1) (Icc 1 N) (Icc 1 N) n (-(1/2))
  simp only [← hmain,← sq,one_pow,show (-(1/2):ℝ)+1=1/2 by norm_num] at h
  rw [binarySingularIntegral,h]
  have row (i : ℕ) : (∑ j ∈ Icc 1 N, if i+j=n then (1:ℂ) else 0) =
      if 1 ≤ n-i ∧ n-i ≤ N then 1 else 0 := by
    by_cases hi : i<n
    · simp_rw [show ∀ j : ℕ, i+j=n ↔ j=n-i from fun j => by omega]
      simp only [sum_ite_eq',mem_Icc]
    · rw [ite_eq_right (by omega : ¬ (1 ≤ n-i ∧ n-i ≤ N))]
      apply sum_eq_zero
      intro j hj
      have := (mem_Icc.mp hj).1
      simp [show i+j≠n by omega]
  simp_rw [row]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem weighted_integral (N n : ℕ) :
    (weighted n N : ℂ) = representationIntegral (fun α => primeExpSum N α ^ 2 * e (-α*n)) := by
  rw [representationIntegral]
  simp only [primeExpSum,Nat.floor_natCast,sq,integral_expSum_mul_expSum_mul_e_neg]
  unfold weighted coeff segment
  rw [sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i<n
  · simp_rw [show ∀ j : ℕ, i+j=n ↔ j=n-i from fun j => by omega]
    simp only [sum_ite_eq',mem_Icc]
    split <;> simp
  · rw [ite_eq_right (by omega : ¬ (1 ≤ n-i ∧ n-i ≤ N)),Complex.ofReal_zero]
    symm
    apply sum_eq_zero
    intro j hj
    have := (mem_Icc.mp hj).1
    simp [show i+j≠n by omega]

private theorem norm_binary_tail_integral_le {f : ℝ → ℂ} (hf : Continuous f)
    {H : ℝ} (hH : 0 < H) (hhalf : H ≤ 1 / 2)
    (hb : ∀ x ∈ Set.Icc H (1 / 2), ‖f x‖ ≤ 1 / (4 * x ^ 2)) :
    ‖∫ x in H..(1 / 2), f x‖ ≤ 1 / (4 * H) := by
  have hz : (0 : ℝ) ∉ Set.uIcc H (1 / 2) := by
    rw [Set.uIcc_of_le hhalf]
    exact fun h => hH.not_ge h.1
  have hc : ContinuousOn (fun x : ℝ => 1 / (4 * x ^ 2)) (Set.uIcc H (1 / 2)) := by
    apply continuousOn_const.div (continuous_const.mul (continuous_id.pow 2)).continuousOn
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hz hx
    change (4 : ℝ) * x ^ 2 ≠ 0
    exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero _ hx0)
  apply (intervalIntegral.norm_integral_le_integral_norm hhalf).trans
  apply (intervalIntegral.integral_mono_on hhalf (hf.norm.intervalIntegrable _ _)
    hc.intervalIntegrable hb).trans
  have he (x : ℝ) : 1 / (4 * x ^ 2) = (1 / 4) * x ^ (-2 : ℤ) := by
    simp [zpow_neg, div_mul_eq_div_mul_one_div, one_div, mul_comm]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
  norm_num
  field_simp [hH.ne']
  nlinarith [sq_nonneg H]

theorem window_tail (N n : ℕ) {H : ℝ}
    (hH : 0 < H) (hhalf : H ≤ 1 / 2) :
    ‖binarySingularIntegral N n H - ((segment n N).card:ℂ)‖ ≤ 1 / (2 * H) := by
  let f := fun β : ℝ => mainExpSum N β ^ 2 * e (-β * n)
  have hf : Continuous f :=
    ((continuous_mainExpSum N).pow 2).mul (continuous_e.comp (continuous_neg.mul continuous_const))
  have hb {β : ℝ} (hβ : 0 < |β|) (hh : |β| ≤ 1 / 2) : ‖f β‖ ≤ 1 / (4 * |β| ^ 2) := by
    dsimp only [f]
    rw [norm_mul, norm_e, mul_one, norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_mainExpSum_le_inv_two_abs N hβ hh) 2).trans_eq
    ring
  have hpos := norm_binary_tail_integral_le hf hH hhalf (fun x hx => by
    have hx0 : 0 < x := hH.trans_le hx.1
    simpa only [abs_of_pos hx0] using hb (abs_pos.mpr hx0.ne') (by simpa only [abs_of_pos hx0] using hx.2))
  have hneg := norm_binary_tail_integral_le (hf.comp continuous_neg) hH hhalf (fun x hx => by
    have hx0 : 0 < x := hH.trans_le hx.1
    simpa only [Function.comp_apply, abs_neg, abs_of_pos hx0] using
      hb (β := -x) (by simpa only [abs_neg, abs_of_pos hx0] using hx0) (by simpa only [abs_neg, abs_of_pos hx0] using hx.2))
  change ‖∫ x in H..(1 / 2), f (-x)‖ ≤ _ at hneg
  rw [intervalIntegral.integral_comp_neg] at hneg
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-(1 / 2)) (-H)) (hf.intervalIntegrable (-H) H)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-(1 / 2)) H) (hf.intervalIntegrable H (1 / 2))
  rw [← segment_half N n, binarySingularIntegral, binarySingularIntegral]
  change ‖(∫ x in (-H)..H, f x) - ∫ x in (-(1 / 2))..(1 / 2), f x‖ ≤ _
  rw [← h2, ← h1, show ∀ u v w : ℂ, v - (u + v + w) = -(u + w) by intros; ring, norm_neg]
  apply (norm_add_le _ _).trans
  exact (add_le_add hneg hpos).trans_eq (by ring)

theorem window_model {N n M : ℕ} (hn : 1 ≤ n) (hnN : 1 ≤ N)
    (hM : 1 ≤ M) (hMN : 2*(M:ℝ)^2 ≤ N) :
    ‖(∑ q ∈ Icc 1 M, (singularTermBinary q n:ℂ)*binarySingularIntegral N n (1/(q*((N:ℝ)/M)))) -
      (goldbachBinarySingularSeries n:ℂ) * ((segment n N).card:ℂ)‖ ≤
      (N/(M:ℝ)^(1/8:ℝ))*binarySeriesMoment n := by
  let S := Icc 1 M
  let z := fun q : ℕ => (singularTermBinary q n:ℂ)
  let J := fun q : ℕ => binarySingularIntegral N n (1/(q*((N:ℝ)/M)))
  let c : ℂ := (segment n N).card
  let b := fun q : ℕ => (q:ℝ)^(1/8:ℝ)*|singularTermBinary q n|
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  have hNp : (0:ℝ)<N := by exact_mod_cast hnN
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hr : 0 < (M:ℝ)^(1/8:ℝ) := Real.rpow_pos_of_pos hMp _
  have hn' : ‖c‖ ≤ N := by simpa [c] using (show ((segment n N).card:ℝ) ≤ N by exact_mod_cast seg_length n N)
  let u := fun q : ℕ => if q∈S then z q*J q else 0
  have hu : Summable u := summable_of_ne_finset_zero (s := S) (fun q hq => by simp [u,hq])
  have hz : Summable (fun q => z q*c) := ((Complex.ofRealCLM.hasSum (summable_singularTermBinary hn).hasSum).summable).mul_right c
  have hu' : ∑' q, u q = ∑ q ∈ S, z q*J q := by
    rw [tsum_eq_sum (s := S) (fun q hq => by simp [u,hq])]
    exact sum_congr rfl (fun q hq => by simp [u,hq])
  have hz' : ∑' q, z q*c = (goldbachBinarySingularSeries n:ℂ)*c := by
    rw [tsum_mul_right]
    congr 1
    exact (Complex.ofReal_tsum _).symm
  have hpt (q : ℕ) : ‖u q-z q*c‖ ≤ (N/(M:ℝ)^(1/8:ℝ))*b q := by
    by_cases hq : q = 0
    · subst q; simp [u,z,b,S]
    have hqp : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hqr := Real.rpow_pos_of_pos hqp (1/8)
    have hfactor : N*((q:ℝ)/M)^(1/8:ℝ)*|singularTermBinary q n| = (N/(M:ℝ)^(1/8:ℝ))*b q := by
      rw [Real.div_rpow hqp.le hMp.le]
      dsimp [b]; ring
    rw [← hfactor]
    by_cases hs : q∈S
    · obtain ⟨hq1,hqM⟩ := mem_Icc.mp hs
      have hqM' : (q:ℝ) ≤ M := by exact_mod_cast hqM
      have hQ : 0 < (N:ℝ)/M := div_pos hNp hMp
      have hlarge : 2 ≤ (q:ℝ)*(N/M) := by
        have ht : 2 ≤ (N:ℝ)/M := (le_div_iff₀ hMp).mpr (by nlinarith)
        exact ht.trans (le_mul_of_one_le_left hQ.le (by exact_mod_cast hq1))
      have hj := window_tail N n (one_div_pos.mpr (mul_pos hqp hQ))
        (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hlarge)
      have hratio : (q:ℝ)/M ≤ ((q:ℝ)/M)^(1/8:ℝ) := by
        conv_lhs => rw [← Real.rpow_one ((q:ℝ)/M)]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hqp hMp)
          ((div_le_one hMp).mpr hqM') (by norm_num)
      have hj' : ‖J q-c‖ ≤ (N:ℝ)*((q:ℝ)/M)^(1/8:ℝ) := by
        apply hj.trans
        calc
          _ = (N:ℝ)*((q:ℝ)/M)/2 := by field_simp
          _ ≤ (N:ℝ)*((q:ℝ)/M) := by have := div_nonneg hqp.le hMp.le; nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hratio hNp.le
      simp only [u,hs,ite_true,← mul_sub,norm_mul,z,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hj' (abs_nonneg _)).trans_eq (mul_comm _ _)
    · have hMq : M ≤ q := by have : q ∉ Icc 1 M := hs; simp only [mem_Icc,not_and] at this; specialize this (by omega); omega
      have h1 : 1 ≤ ((q:ℝ)/M)^(1/8:ℝ) := Real.one_le_rpow ((one_le_div hMp).mpr (by exact_mod_cast hMq)) (by norm_num)
      simp only [u,hs,ite_false,zero_sub,norm_neg,norm_mul,z,Complex.norm_real,Real.norm_eq_abs]
      rw [mul_comm |singularTermBinary q n|]
      gcongr
      exact hn'.trans (le_mul_of_one_le_right hNp.le h1)
  have hb := (summable_binarySeriesMoment hn).mul_left ((N:ℝ)/(M:ℝ)^(1/8:ℝ))
  change ‖(∑ q ∈ S,z q*J q) - (goldbachBinarySingularSeries n:ℂ)*c‖ ≤ _
  rw [← hu', ← hz', ← hu.tsum_sub hz]
  calc
    _ ≤ ∑' q, ‖u q-z q*c‖ := norm_tsum_le_tsum_norm (hu.sub hz).norm
    _ ≤ ∑' q, (N/(M:ℝ)^(1/8:ℝ))*b q := (hu.sub hz).norm.tsum_le_tsum hpt hb
    _ = _ := by rw [tsum_mul_left]; rfl

#print axioms segment_half
#print axioms weighted_integral
#print axioms window_model

end ZwsAudit.Windows
end
