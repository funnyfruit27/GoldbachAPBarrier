import ZwsCheckCenterCost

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

lemma cube_le (hx : α ≤ 1) : |cube α| ≤ 1 := by
  rw [cube,abs_of_nonneg (pow_nonneg (le_max_left _ _) _)]
  exact pow_le_one₀ (le_max_left _ _) (max_le zero_le_one hx)

lemma lip (ha : α ≤ 1) (hb : β ≤ 1) :
    |cube α - cube β| ≤ 3 * |α-β| := by
  let u := max 0 α
  let v := max 0 β
  have hu : 0 ≤ u := le_max_left _ _
  have hv : 0 ≤ v := le_max_left _ _
  have ha' : u ≤ 1 := max_le zero_le_one ha
  have hb' : v ≤ 1 := max_le zero_le_one hb
  have h : |u-v| ≤ |α-β| := by
    have h1 := le_abs_self (α-β)
    have h2 := neg_le_abs (α-β)
    have h3 := abs_nonneg (α-β)
    rw [abs_le]
    simp only [u,v,max_def]
    split_ifs <;> constructor <;> linarith
  change |u^3-v^3| ≤ _
  rw [show u^3-v^3=(u^2+u*v+v^2)*(u-v) by ring,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ u^2+u*v+v^2)]
  exact mul_le_mul (by nlinarith) h (abs_nonneg _) (by norm_num)

theorem card_bound {f : ℝ → ℝ} (hm : 0 < m) (hc : 0 ≤ C)
    (h : ∀ x, 0 ≤ x → |f x| ≤ C) :
    |Hinge.mark n f m| ≤ (2:ℝ)^m.primeFactors.card * C := by
  have eq : Hinge.mark n f m = ∑ d ∈ m.divisors.filter Squarefree,
      mob d * f (coordinate n d) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro d hd he
    have hh : ¬Squarefree d := fun h => he (mem_filter.mpr ⟨hd,h⟩)
    simp [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hh]
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ m.divisors.filter Squarefree, C := by
      refine sum_le_sum fun d _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le d)).trans (h _ (Cube.x_nn n d))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_sf hm) hc

lemma peak_bound (n : ℕ) (hm : 0 < m) (hz : Z ≤ 1) :
    |Hinge.mark n (peak Z) m| ≤ (2:ℝ)^m.primeFactors.card := by
  simpa only [mul_one] using card_bound (n:=n) (f:=peak Z) hm zero_le_one
    (fun _ hx => cube_le (by linarith))

lemma change_bound (n : ℕ) (hm : 0 < m) (ha : α ≤ 1) (hb : β ≤ 1) :
    |Hinge.mark n (peak α) m - Hinge.mark n (peak β) m| ≤
      (2:ℝ)^m.primeFactors.card * (3 * |α-β|) := by
  rw [Hinge.mark,Hinge.mark,← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine card_bound (f:=fun x => peak α x - peak β x) hm (by positivity) fun x hx => ?_
  have h := lip (show α-x ≤ 1 by linarith) (show β-x ≤ 1 by linarith)
  rwa [sub_sub_sub_cancel_right] at h

#print axioms lip
#print axioms peak_bound
#print axioms change_bound

end ZwsAudit.Center
end
