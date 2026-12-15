import ZwsCheckArcMoment
import ZwsCheckArch

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the binary model summation in lixiang90 and contributors,
GoldbachBinaryMajorArcs (via Goldbach-Proofs 49ca6da4). We use a first
logarithmic moment. This is a uniform estimate at one frequency n.
-/
theorem log_piece (u : 1 ≤ q) (w : q ≤ M) (t : 2 ≤ M) :
    (q:ℝ)/M ≤ (1+Real.log q)/Real.log M := by
  have a : 0 < (q:ℝ) := by exact_mod_cast u
  have g : (q:ℝ) ≤ M := by exact_mod_cast w
  have m₀ := a.trans_le g
  have h := Real.log_pos (show 1 < (M:ℝ) by exact_mod_cast t)
  have v := Real.log_le_sub_one_of_pos (div_pos m₀ a)
  rw [Real.log_div m₀.ne' a.ne',le_sub_iff_add_le,le_div_iff₀ a] at v
  rw [div_le_div_iff₀ m₀ h]
  linarith only [v,mul_le_mul_of_nonneg_left g (Real.log_natCast_nonneg q),a]

theorem log_major_model (hn : 1 ≤ n) (e : Even n) (l : 1 ≤ Real.log n)
    (hnN : 1 ≤ N) (hM : 2 ≤ M) (hMN : 2*(M:ℝ)^2 ≤ N)
    (hy : N ≤ Y) (hy' : Y ≤ 2*N) :
    ‖(∑ q ∈ Icc 1 M, (singularTermBinary q n:ℂ)*
        binarySingularIntegral N n (1/(q*((Y:ℝ)/M)))) -
      (singularSeries n:ℂ) * ((segment n N).card:ℂ)‖ ≤
      (N/Real.log M)*ceilingCost n := by
  let S := Icc 1 M
  let z := fun q : ℕ => (singularTermBinary q n:ℂ)
  let J := fun q : ℕ => binarySingularIntegral N n (1/(q*((Y:ℝ)/M)))
  let c : ℂ := (segment n N).card
  have hMp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hNp : (0:ℝ)<N := by exact_mod_cast hnN
  have hy₁ : (N:ℝ) ≤ Y := by exact_mod_cast hy
  have hy₂ : (Y:ℝ) ≤ 2*N := by exact_mod_cast hy'
  have hyp := hNp.trans_le hy₁
  have hM1 : (1:ℝ)<M := by exact_mod_cast hM
  have hl := Real.log_pos hM1
  have hn' : ‖c‖ ≤ N := by
    simpa [c] using (show ((segment n N).card:ℝ) ≤ N by exact_mod_cast seg_length n N)
  let u := fun q : ℕ => if q∈S then z q*J q else 0
  have hu : Summable u := summable_of_ne_finset_zero (s := S) (fun q hq => by simp [u,hq])
  have hz : Summable (fun q => z q*c) :=
    ((Complex.ofRealCLM.hasSum (summable_singularTermBinary hn).hasSum).summable).mul_right c
  have hu' : ∑' q, u q = ∑ q ∈ S, z q*J q := by
    rw [tsum_eq_sum (s := S) (fun q hq => by simp [u,hq])]
    exact sum_congr rfl (fun q hq => by simp [u,hq])
  have hz' : ∑' q, z q*c = (singularSeries n:ℂ)*c := by
    rw [tsum_mul_right,← same_series hn e]
    congr 1
    exact (Complex.ofReal_tsum _).symm
  have hpt (q : ℕ) : ‖u q-z q*c‖ ≤ (N/Real.log M)*cost n q := by
    by_cases hq : q = 0
    · subst q; simp [u,z,cost,ram,S]
    have hqp : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hfactor : N*((1+Real.log q)/Real.log M)*|singularTermBinary q n| =
        (N/Real.log M)*cost n q := by
      unfold cost ram
      ring
    rw [← hfactor]
    by_cases hs : q∈S
    · obtain ⟨hq1,hqM⟩ := mem_Icc.mp hs
      have hQ : 0 < (Y:ℝ)/M := div_pos hyp hMp
      have hlarge : 2 ≤ (q:ℝ)*(Y/M) := by
        have ht : 2 ≤ (Y:ℝ)/M := (le_div_iff₀ hMp).mpr (by nlinarith)
        exact ht.trans (le_mul_of_one_le_left hQ.le (by exact_mod_cast hq1))
      have hm := window_tail N n (one_div_pos.mpr (mul_pos hqp hQ))
        (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hlarge)
      have hj' : ‖J q-c‖ ≤ (N:ℝ)*((1+Real.log q)/Real.log M) := by
        apply hm.trans
        calc
          _ = (Y:ℝ)*((q:ℝ)/M)/2 := by field_simp
          _ ≤ (N:ℝ)*((q:ℝ)/M) := by linarith only [mul_le_mul_of_nonneg_right hy₂ (div_nonneg hqp.le hMp.le)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (log_piece hq1 hqM hM) hNp.le
      simp only [u,hs,ite_true,← mul_sub,norm_mul,z,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hj' (abs_nonneg _)).trans_eq (mul_comm _ _)
    · have hMq : M ≤ q := by
        have : q ∉ Icc 1 M := hs
        simp only [mem_Icc,not_and] at this
        specialize this (by omega);omega
      have h₁ := Real.log_le_log hMp (show (M:ℝ) ≤ q by exact_mod_cast hMq)
      have h1 : 1 ≤ (1+Real.log q)/Real.log M := (one_le_div hl).mpr (by linarith)
      simp only [u,hs,ite_false,zero_sub,norm_neg,norm_mul,z,Complex.norm_real,Real.norm_eq_abs]
      rw [mul_comm |singularTermBinary q n|]
      exact mul_le_mul_of_nonneg_right (hn'.trans (le_mul_of_one_le_right hNp.le h1)) (abs_nonneg _)
  have v := moment hn e l
  have hb := v.1.mul_left ((N:ℝ)/Real.log M)
  change ‖(∑ q ∈ S,z q*J q) - (singularSeries n:ℂ)*c‖ ≤ _
  rw [← hu', ← hz', ← hu.tsum_sub hz]
  calc
    _ ≤ ∑' q, ‖u q-z q*c‖ := norm_tsum_le_tsum_norm (hu.sub hz).norm
    _ ≤ ∑' q, (N/Real.log M)*cost n q := (hu.sub hz).norm.tsum_le_tsum hpt hb
    _ ≤ _ := by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left v.2 (by positivity)

#print axioms log_major_model

end ZwsAudit.Arc
end
