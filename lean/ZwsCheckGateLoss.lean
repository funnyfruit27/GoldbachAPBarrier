import ZwsCheckGateCaps
import ZwsCheckRackLoss

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Slice ZwsAudit.Zero ZwsAudit.Balance
open PrimeSimplex MeasureTheory
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma region_iff (w : Fin d → ℝ) :
    w ∈ PrimeSimplex.region (plain (1/6)) ↔
      (∀ i, 1/6 ≤ w i) ∧ (∑ i, w i) ≤ 5/6 := by
  change plain (1/6) (lift w) ↔ _
  rw [plain_iff]
  constructor
  · rintro ⟨h,_⟩
    refine ⟨fun i => by simpa only [lift_cast] using h i.castSucc,?_⟩
    have hl := h (Fin.last d)
    rw [lift_last] at hl
    linarith
  · rintro ⟨h,hs⟩
    refine ⟨?_,lift_sum w⟩
    intro i
    induction i using Fin.lastCases with
    | last => rw [lift_last]; linarith
    | cast i => rw [lift_cast]; exact h i

lemma scaled {s : ℝ} (h : s+d/6=5/6) (v : Fin d → ℝ) :
    Rack.integrand v = 6^(d+1)*(volumeFactor s v)⁻¹ := by
  have hh : volumeFactor s v = 6^(d+1)*((∏ i, v i)*(1-∑ i, v i)) := by
    rw [volumeFactor,h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_succ]
    ring
  rw [Rack.product_eq,hh,mul_inv ((6:ℝ)^(d+1)),← mul_assoc,
    mul_inv_cancel₀ (show (6:ℝ)^(d+1) ≠ 0 by positivity),one_mul]

def rate (d : ℕ) := weightedMass (plain (1/6)) (fun _ : Fin d → ℝ => (1:ℝ))

theorem major {s c : ℝ} (hs : 0 ≤ s) (h : s+d/6=5/6) (hc : 0 < c) :
    rate d ≤ 6^(d+1) * calcBound d s c / (d+1).factorial := by
  have he : body d s = PrimeSimplex.region (plain (k:=d) (1/6)) := by
    ext v
    rw [region_iff,body,h]
    rfl
  have hi : IntegrableOn (fun v : Fin d → ℝ => (volumeFactor s v)⁻¹) (body d s) :=
    ((cont_factor (d:=d) s).continuousOn.inv₀ (s:=body d s) fun _ hv => ((by positivity : 0 < 1+6*s).trans_le
      (lower hv)).ne').integrableOn_compact (compact_body d s)
  have hr : Continuous (fun v : Fin d → ℝ => roof (1+6*s) c (volumeFactor s v)) := by
    have ht : Continuous (fun v : Fin d → ℝ => volumeFactor s v) := cont_factor s
    unfold roof
    fun_prop
  have hu : (∫ v in body d s, (volumeFactor s v)⁻¹) ≤ calcBound d s c := by
    rw [← roof_integral]
    refine setIntegral_mono_on hi (hr.continuousOn.integrableOn_compact (compact_body d s))
      (compact_body d s).measurableSet ?_
    intro v hv
    exact inv_roof (by positivity) hc (lower hv)
  unfold rate weightedMass
  simp only [one_mul,← he]
  change (∫ v in body d s, Rack.integrand v) / _ ≤ _
  simp_rw [scaled h]
  rw [integral_const_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)

theorem three : rate 2 < 689/1000 :=
  lt_of_le_of_lt (major (s:=1/2) (c:=7) (by norm_num) (by norm_num) (by norm_num)) limit3

theorem four : rate 3 < 75/1000 :=
  lt_of_le_of_lt (major (s:=1/3) (c:=9/2) (by norm_num) (by norm_num) (by norm_num)) limit4

theorem five : rate 4 < 875/1000000 :=
  lt_of_le_of_lt (major (s:=1/6) (c:=12/5) (by norm_num) (by norm_num) (by norm_num)) limit5

#print axioms region_iff
#print axioms scaled
#print axioms major
#print axioms three
#print axioms four
#print axioms five

end ZwsAudit.Gate
end
