import ZwsCheckCrownMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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

def multiples (p M : ℕ) := (Icc 1 M).filter (fun i => p ∣ i)

lemma scale_mem (hp : 0 < p) :
    v ∈ Icc 1 (M/p) ↔ p*v ∈ multiples p M := by
  rw [multiples,mem_filter,mem_Icc,mem_Icc,Nat.le_div_iff_mul_le hp,mul_comm v p]
  exact ⟨fun h => ⟨⟨Nat.mul_pos hp h.1,h.2⟩,dvd_mul_right _ _⟩,
    fun h => ⟨by cases v <;> simp_all,h.1.2⟩⟩

lemma scale_set (hp : 0 < p) (M : ℕ) :
    multiples p M = (Icc 1 (M/p)).image (fun v => p*v) := by
  ext m
  rw [mem_image]
  refine ⟨fun hm => ?_,?_⟩
  · obtain ⟨v,rfl⟩ := (mem_filter.mp hm).2
    exact ⟨v,(scale_mem hp).mpr hm,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact (scale_mem hp).mp hv

lemma multiple_sum (hp : 0 < p) (M : ℕ) (a : ℕ → ℝ) :
    (∑ v ∈ multiples p M, a v) = ∑ j ∈ Icc 1 (M/p), a (p*j) := by
  rw [scale_set hp, sum_image]
  exact fun _ _ _ _ hm => Nat.eq_of_mul_eq_mul_left hp hm

lemma multiple_card (hp : 0 < p) (M : ℕ) : (multiples p M).card = M/p := by
  rw [scale_set hp,card_image_of_injective _ (fun _ _ hm => Nat.eq_of_mul_eq_mul_left hp hm)]
  simp

lemma floor_cost (hd : 0 < d) (x : ℕ) :
    |(x:ℝ)/d - ((x/d:ℕ):ℝ)| ≤ 1 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h1 : ((x/d:ℕ):ℝ)*d ≤ x := by exact_mod_cast Nat.div_mul_le_self x d
  have h2 : (x:ℝ) ≤ (((x/d:ℕ):ℝ)+1)*d := by
    exact_mod_cast (le_of_lt ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)))
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd').mpr h1)),sub_le_iff_le_add]
  rw [add_comm,div_le_iff₀ hd']
  exact h2

#print axioms multiple_card
#print axioms floor_cost

end ZwsAudit.Pivot
end
