import ZwsCheckProductBoxFactor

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

lemma endpoints (he : eligible y r s t) :
    3*sizeAt y < r*s*t ∧ r*s*t ≤ 5*sizeAt y := by
  obtain ⟨hr,hs,ht⟩ := he
  have h1 := (in_slice.mp hr).1.pos
  have h2 := (in_slice.mp hs).1.pos
  obtain ⟨_,hl,hu⟩ := (ZwsAudit.in_box (by unfold partAt;positivity)).mp ht
  unfold partAt at hl hu
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at hl
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hu
  rw [mul_comm (r*s)]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

lemma t_prime (he : eligible y r s t) : t.Prime :=
  ((ZwsAudit.in_box (by unfold partAt;positivity)).mp he.2.2).1

lemma pool_range (hp : p ∈ pool y) : 3*sizeAt y < p ∧ p ≤ 5*sizeAt y := by
  obtain ⟨r,s,t,he,rfl⟩ := in_pool.mp hp
  exact endpoints he

lemma pool_odd (hy : 10 ≤ y) (hp : p ∈ pool y) : Odd p := by
  obtain ⟨r,s,t,he,rfl⟩ := in_pool.mp hp
  obtain ⟨h1,h2,h3,_⟩ := part_steps hy he
  exact (((in_slice.mp he.1).1.odd_of_ne_two (by omega)).mul
    ((in_slice.mp he.2.1).1.odd_of_ne_two (by omega))).mul
    ((t_prime he).odd_of_ne_two (by omega))

#print axioms endpoints
#print axioms pool_range
#print axioms pool_odd

end ZwsAudit.ProductBox
end
