import ZwsCheckCenterConvolution

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

open AquilaHinge

lemma base (g : Global) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ C*y^(-(1/4:ℝ)) := by
  have hm := mertens_small g
  exact baseFromMertens (mertens_bound g) (GoldbachGrahamMoebius.hc_moebius_aux_axer hm)
    (GoldbachMoebiusLog.tendsto_logMoebiusSum_one hm) (1/4) (by norm_num) (by norm_num)

theorem bounded (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℝ), 2 ≤ n → Even n → 0 ≤ z →
      |Hinge.average n z - sigma n| ≤ C * sigma n := by
  obtain ⟨K,hK,hb⟩ := base g
  obtain ⟨D,hD,hd⟩ := correction_bound
  have hK' := zero_lt_one.trans_le hK
  refine ⟨K*D,by positivity,fun n z hn ev hz => ?_⟩
  have hbase (y : ℝ) (hy : 1 ≤ y) : |baseHinge y - 1| ≤ K*y^(-(0:ℝ)) :=
    (hb _ hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)) hK'.le)
  have h := generic n z hn ev hz (le_refl 0) hK hbase (hd n hn ev).1
  rw [neg_zero,Real.rpow_zero,mul_one] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (hd n hn ev).2 hK'.le)

theorem decay (g : Global) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℝ), 2 ≤ n → Even n → δ ≤ z →
      |Hinge.average n z - sigma n| ≤ C * (n:ℝ)^(-(δ/8)) := by
  obtain ⟨K,hK,hb⟩ := base g
  obtain ⟨D,hD,he⟩ := weightedCorrectionBound (1/4) (δ/8) (by norm_num) (by positivity)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨K*D,by positivity,fun n z hn ev hz => ?_⟩
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 := zero_lt_one.trans_le hn1
  obtain ⟨hm,hM⟩ := he n (by omega)
  refine (generic n z hn ev (hd.le.trans hz) (by norm_num) hK hb hm).trans
    ((mul_le_mul_of_nonneg_left hM (by positivity)).trans ?_)
  rw [← Real.rpow_mul hn0.le,mul_mul_mul_comm,← Real.rpow_add hn0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)

#print axioms bounded
#print axioms decay

end ZwsAudit.Center
end
