import ZwsCheckProductBoxAll

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma cost_point (hy : 10 ≤ y) (hh : h ∈ centres y) :
    costAt y h ≤ 120000 * capacityAt (2*h) := by
  obtain ⟨hn,hs,_⟩ := even_room hy hh
  have hr := corridor_at hh
  have hz : y^12 ≤ 2*h := (Nat.pow_le_pow_right (by omega : 1 ≤ y)
    (by decide : 12 ≤ 64)).trans (room_lower hr)
  have ha : ∀ p ∈ picked y (2*h), Twins.both (2*h) y p :=
    fun _ hp => (pair_info hy hp).2.2.1
  have he := Twins.discount hn (even_two_mul _) (by omega) hz ha (m:=1) le_rfl (by change 1 ≤ 2*h;omega)
  simp only [one_dvd,filter_true,Nat.cast_one,div_one] at he
  have hl := (room_logs hy hr).2.2
  have hx := pow_le_pow_left₀ (log_nn _) hl 2
  refine (mul_le_mul he hx (sq_nonneg _) (Twins.scale_nonneg hn (even_two_mul _) y)).trans ?_
  have hly : 0 < log y := log_pos (by exact_mod_cast (by omega : 1 < y))
  have hb := capacity_nonneg hn (even_two_mul _)
  calc
    _ = (26*66^2:ℝ) * capacityAt (2*h) := by
      unfold Twins.scale capacityAt
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hb

lemma cost_density (hy : 10 ≤ y) (hh : h ∈ centres y) :
    costAt y h ≤ (10:ℝ)*sizeAt y / 1000000000 * sigma (2*h) +
      if h ∈ rich y then 1200000*(sizeAt y:ℝ)*sigma (2*h) else 0 := by
  have hn := (even_room hy hh).2.1
  have hu : ((2*h:ℕ):ℝ) ≤ 10*(sizeAt y:ℝ) := by exact_mod_cast (corridor_at hh).2
  have hx : capacityAt (2*h) ≤ sigma (2*h)*(10*sizeAt y : ℝ) :=
    mul_le_mul_of_nonneg_left hu hn
  by_cases ht : h ∈ rich y
  · rw [ite_eq_left ht]
    refine (cost_point hy hh).trans ?_
    linarith only [hx,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (sizeAt y)) hn]
  rw [ite_eq_right ht,add_zero]
  have he : costAt y h < capacityAt (2*h) / 1000000000 :=
    lt_of_not_ge (fun h0 => ht (mem_filter.mpr ⟨hh,h0⟩))
  linarith only [hx,he]

#print axioms cost_point
#print axioms cost_density

end ZwsAudit.ProductBox
end
