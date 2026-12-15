import ZwsCheckCubeDiff

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma small_entry (hs : Chosen n m j U) (hq : q ∈ U) :
    coordinate n q ≤ period j * tight n j q := by
  have hh : ampl j * coordinate n q ≤ tight n j q := by
    refine le_min ?_ ?_
    · have h := mul_le_mul_of_nonneg_left (hs.low _ hq) (ampl_pos j).le
      rw [mul_left_comm,product_period,mul_one] at h
      exact h
    linarith only [mul_nonneg (ampl_pos j).le (x_nn n q)]
  have h := mul_le_mul_of_nonneg_left hh (period_pos j).le
  rwa [← mul_assoc,mul_comm (period j),product_period,one_mul] at h

lemma large_entry (hs : Chosen n m j U) (hq : q ∈ m.primeFactors \ U) :
    tight n j q = 2 := by
  obtain ⟨hp,he⟩ := mem_sdiff.mp hq
  have h1 : period j ≤ coordinate n q :=
    le_of_not_gt fun h => he (hs.cover (mem_filter.mpr ⟨hp,h⟩))
  exact min_eq_left (by linarith only [product_period j,
    mul_le_mul_of_nonneg_left h1 (ampl_pos j).le])

lemma group_bound (hs : Chosen n m j U) :
    (2:ℝ)^(m.primeFactors \ U).card * (∏ q ∈ U, coordinate n q) ≤
      period j ^ 3 * radProd (tight n j) m := by
  have h1 := Finset.prod_le_prod₀ (s:=U) (fun q _ => x_nn n q) (fun q hq => small_entry hs hq)
  rw [prod_mul_distrib,prod_const] at h1
  have h2 : period j ^ U.card = period j ^ 3 := by
    rcases hs.max with h|h
    · simp [h,period,ampl]
    rw [h]
  rw [h2] at h1
  have h3 : (∏ q ∈ m.primeFactors \ U, tight n j q) = (2:ℝ)^(m.primeFactors \ U).card := by
    rw [← prod_const]
    exact prod_congr rfl fun _ h => large_entry hs h
  rw [radProd,← prod_sdiff hs.sub,h3,mul_left_comm (period j ^ 3)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma saved (hm : 1 < m) (hx : coordinate n m.minFac ≤ T) (j : ℕ) :
    radProd (tight n j) m ≤ sqrt (ampl j * T) * radProd (envelope n j) m := by
  have hq : m.minFac ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _,by omega⟩
  rw [radProd,radProd,← mul_prod_erase _ _ hq,← mul_prod_erase _ (envelope n j) hq,← mul_assoc]
  exact mul_le_mul (saving hx j)
    (Finset.prod_le_prod₀ (fun q _ => cap_nn n j q) (fun q _ => comparison n j q))
    (prod_nonneg fun q _ => cap_nn n j q)
    (mul_nonneg (Real.sqrt_nonneg _) (env_nn _ _ _))

#print axioms small_entry
#print axioms large_entry
#print axioms group_bound
#print axioms saved

end ZwsAudit.Cube
end
