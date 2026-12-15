import ZwsCheckGateRegion

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/-- On the slack-s simplex the product of the rescaled coordinates is at least 1+6s. -/
theorem lower {s : ℝ} {v : Fin d → ℝ} (hv : v ∈ body d s) :
    1+6*s ≤ volumeFactor s v := by
  induction d generalizing s with
  | zero => simp [volumeFactor]
  | succ d ih =>
    obtain ⟨x,y,rfl⟩ : ∃ (x : ℝ) (y : Fin d → ℝ), v = Fin.cons x y :=
      ⟨v 0,Fin.tail v,(Fin.cons_self_tail v).symm⟩
    obtain ⟨⟨hx,ht⟩,hy⟩ := (split_body x y).mp hv
    rw [split_factor]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hy) (by linarith : 0 ≤ 6*x))
    nlinarith only [mul_nonneg (show 0 ≤ 6*x-1 by linarith) (sub_nonneg.mpr ht)]

/-- Quadratic majorant of 1/x on [a,∞), with contact at a and double contact at c. -/
def roof (a c x : ℝ) := (x^2 - (a+2*c)*x + (c^2+2*a*c))/(a*c^2)

lemma roof_identity (a c x : ℝ) :
    x*(x^2 - (a+2*c)*x + (c^2+2*a*c))-a*c^2=(x-a)*(x-c)^2 := by ring

theorem inv_roof {a c x : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : a ≤ x) :
    x⁻¹ ≤ roof a c x := by
  rw [inv_le_iff_one_le_mul₀ (ha.trans_le hx),roof,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < a*c^2)]
  linarith only [roof_identity a c x,mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-c))]

def calcBound (d : ℕ) (s c : ℝ) :=
  (moment d 2 s - (1+6*s+2*c)*moment d 1 s +
    (c^2+2*(1+6*s)*c)*moment d 0 s) / ((1+6*s)*c^2)

lemma roof_integral (d : ℕ) (s c : ℝ) :
    (∫ v in body d s, roof (1+6*s) c (volumeFactor s v)) = calcBound d s c := by
  have h (r : ℕ) : IntegrableOn (fun v : Fin d → ℝ => volumeFactor s v ^ r) (body d s) :=
    ((cont_factor s).pow r).continuousOn.integrableOn_compact (compact_body _ _)
  let b := 1+6*s+2*c
  let a := c^2+2*(1+6*s)*c
  have he (v : Fin d → ℝ) : roof (1+6*s) c (volumeFactor s v) =
      (volumeFactor s v ^ 2 - b * volumeFactor s v ^ 1 + a * volumeFactor s v ^ 0) /
       ((1+6*s)*c^2) := by simp [roof,a,b]
  simp_rw [he]
  have hi : IntegrableOn (fun v => volumeFactor s v ^ 2 - b * volumeFactor s v ^ 1) (body d s) :=
    (h 2).sub ((h 1).const_mul b)
  rw [integral_div,integral_add hi ((h 0).const_mul a),
    integral_sub (h 2) ((h 1).const_mul b),integral_const_mul,integral_const_mul]
  rfl

#print axioms lower
#print axioms roof_identity
#print axioms inv_roof
#print axioms roof_integral

end ZwsAudit.Gate
end
