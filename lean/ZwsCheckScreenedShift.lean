import ZwsCheckScreenedSmooth
import ZwsCheckScreenedModel

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma shift {z : ℝ} (hl : 0 < log n) (hq : 0 < q) (ht : 0 < t) :
    q*t ∈ Hinge.cutoff n z ↔ t ∈ Hinge.cutoff n (z-coordinate n q) := by
  rw [in_range hl (Nat.mul_pos hq ht),in_range hl ht,coord_mul n hq ht]
  constructor <;> intro h <;> linarith

lemma shift_coeff {z : ℝ} (hl : 0 < log n) (hz : z ≤ 33/100) (hq : q ∈ ambient n)
    (ht : t ∈ Hinge.cutoff n (z-coordinate n q)) :
    -(localMass n q * (Hinge.coeff n (z-coordinate n q) t * localMass n t)) =
      Hinge.coeff n z (q*t) * localMass n (q*t) := by
  have hp := (ambient_spec hl hq).1
  have ht0 : 0 < t := (mem_Icc.mp ht).1
  have hc := hp.coprime_iff_not_dvd.mpr fun he =>
    smaller hl hz ((shift hl hp.pos ht0).mpr ht) hq hq (Nat.mul_dvd_mul_left q he)
  have hq0 := hp.pos
  rw [Hinge.coeff,Hinge.coeff,mass_mult n hc,Zero.mob_mul hc,Zero.mobp hp,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),coordinate]
  field_simp
  ring

lemma multiples {z : ℝ} (hl : 0 < log n) (hz : z ≤ 33/100) (hq : q ∈ ambient n) :
    -(localMass n q * Hinge.average n (z-coordinate n q)) =
      ∑ d ∈ Hinge.cutoff n z, if q ∣ d then Hinge.coeff n z d * localMass n d else 0 := by
  have hp := (ambient_spec hl hq).1.pos
  rw [← sum_filter,main_rewrite,mul_sum,← sum_neg_distrib]
  refine sum_bij (fun t _ => q*t) (fun t ht => mem_filter.mpr
    ⟨(shift hl hp (mem_Icc.mp ht).1).mpr ht,dvd_mul_right q t⟩)
    (fun t _ u _ h => Nat.eq_of_mul_eq_mul_left hp h) ?_ (fun _ ht => shift_coeff hl hz hq ht)
  intro d hd
  obtain ⟨hd,t,rfl⟩ := mem_filter.mp hd
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (mem_Icc.mp hd).1
  exact ⟨t,(shift hl hp ht0).mp hd,rfl⟩

theorem smooth_mean {z : ℝ} (hl : 0 < log n) (hz : z ≤ 33/100) :
    mean n z = Hinge.average n z +
      ∑ q ∈ ambient n, localMass n q * Hinge.average n (z-coordinate n q) := by
  rw [mean,smoothSet,sum_filter,main_rewrite]
  have h := sum_congr (s₁ := Hinge.cutoff n z) rfl
    (fun d hd => split_indicator hl hz hd (Hinge.coeff n z d))
  rw [h,sum_sub_distrib,sum_comm (s:=Hinge.cutoff n z),sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  rw [← multiples hl hz hq,neg_neg]

#print axioms shift_coeff
#print axioms multiples
#print axioms smooth_mean

def projected (n : ℕ) (z : ℝ) :=
  ∑ r ∈ ambient n, localMass n r * mean n (z-coordinate n r)

lemma spread (hl : 0 < log n) (hz : Z ≤ right) :
    projected n Z = (∑ r ∈ ambient n, localMass n r * Hinge.average n (Z-coordinate n r)) +
      ∑ p ∈ pairs n, pairWeight n p * Hinge.average n (Z-location n p) := by
  rw [projected,pairs,sum_product,← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have h1 := (ambient_spec hl hr).2.1
  unfold right at hz
  rw [smooth_mean hl (by linarith only [hz,h1]),mul_add,mul_sum]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [sub_sub,← mul_assoc]
  rfl

lemma price_eq (hl : 0 < log n) : projected n right - projected n left = price n := by
  rw [spread hl le_rfl,spread hl (show left ≤ right by norm_num [left,right]),
    add_sub_add_comm,← sum_sub_distrib,← sum_sub_distrib]
  simp only [price,taper,mul_sub]

#print axioms spread
#print axioms price_eq

end ZwsAudit.Screened
end
