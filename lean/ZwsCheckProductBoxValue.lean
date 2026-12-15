import ZwsCheckProductBoxGap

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

theorem response (hy : 10 ≤ y) (h : corridor y n) (he : eligible y r s t) :
    plain (standard n) (r*s*t) = -log t := by
  obtain ⟨h0,h1,_,_⟩ := part_steps hy he
  have hr := (in_slice.mp he.1).1
  have hs := (in_slice.mp he.2.1).1
  have ht := (t_prime he).pos
  have hp := hr.pos
  have hq := hs.pos
  have hf : (1:ℕ) ∉ ({r,s} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
  have hg : r ∉ ({s} : Finset ℕ) := by simp [h1.ne]
  simp only [plain,mul_ite,mul_zero,← sum_filter,selected hy h he]
  rw [sum_insert hf,sum_insert hg,sum_singleton,Zero.mobp hr,Zero.mobp hs]
  have hu : mob 1 = 1 := by simp [mob]
  rw [hu,Nat.cast_one,log_one,Nat.cast_mul,Nat.cast_mul,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  ring

theorem deep (hy : 10 ≤ y) (h : corridor y n) (hp : p ∈ pool y) :
    plain (standard n) p < -(log n/2) := by
  obtain ⟨r,s,t,he,rfl⟩ := in_pool.mp hp
  have hl := (room_logs hy h).2.2
  have ht : log (y^42:ℕ) ≤ log t := log_order (part_steps hy he).2.2.2.le
  have hx : 0 < log y := log_pos (by exact_mod_cast (by omega : 1 < y))
  rw [Nat.cast_pow,log_pow] at ht
  norm_num at ht
  rw [response hy h he]
  linarith

theorem scale_ok (i : ℕ) : Crown.slopeAt i ≤ 1/2 := by
  have h1 : 1 ≤ Crown.degree i := le_trans (by decide) (Crown.degree_pos i)
  have h2 : (1:ℝ) ≤ Crown.degree i := by exact_mod_cast h1
  have hh : (1:ℝ) ≤ Crown.stretch i := by unfold Crown.stretch;linarith
  have hq : (1:ℝ) ≤ Crown.stretch i ^ 2 := one_le_pow₀ hh
  rw [Crown.slopeAt,div_le_iff₀ (by have := Crown.volume_pos i;positivity),Crown.volume]
  linarith only [hq]

#print axioms response
#print axioms deep
#print axioms scale_ok

end ZwsAudit.ProductBox
end
