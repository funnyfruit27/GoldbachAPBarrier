import ZwsCheckTwinsMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

open scoped ArithmeticFunction.zeta

def liftC : ArithmeticFunction ℝ :=
  ⟨fun j => (j:ℝ)*coeff j, by simp⟩

lemma liftC_mul : liftC.IsMultiplicative := by
  constructor
  · change (1:ℕ)*(coeff 1) = (1:ℝ)
    simp
  · intro a b h
    change ((a*b:ℕ):ℝ) * coeff (a*b) = ((a:ℝ)*coeff a) * ((b:ℝ)*coeff b)
    rw [Nat.cast_mul,coeff_mul h]
    ring

def diffC : ArithmeticFunction ℝ := (μ * liftC)

lemma diffC_mul : diffC.IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_moebius.intCast).mul liftC_mul

lemma expand (n : ℕ) : ∑ d ∈ n.divisors, diffC d = (n:ℝ)*coeff n := by
  rw [← ArithmeticFunction.coe_zeta_mul_apply, diffC,← mul_assoc,
    ArithmeticFunction.coe_zeta_mul_coe_moebius,one_mul]
  rfl

@[simp] lemma diffC_one : diffC 1 = 1 := diffC_mul.map_one

lemma diffC_step (hp : p.Prime) (k : ℕ) :
    diffC (p^(k+1)) = (p:ℝ)^(k+1)*coeff (p^(k+1)) - (p:ℝ)^k*coeff (p^k) := by
  have he (l : ℕ) : ∑ j ∈ range (l+1), diffC (p^j) = (p:ℝ)^l*coeff (p^l) := by
    simpa only [Nat.divisors_prime_pow hp, sum_map, Nat.cast_pow,
      Function.Embedding.coeFn_mk] using expand (p^l)
  rw [← he k,← he (k+1),sum_range_succ _ (k+1)]
  ring

lemma diffC_first (hp : p.Prime) : diffC p = 1/((p:ℝ)-1) := by
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h := diffC_step hp 0
  simp only [zero_add,pow_one,pow_zero,coeff1,one_mul,coeffp hp] at h
  rw [h]
  field_simp
  ring

lemma diffC_second (hp : p.Prime) : diffC (p^2) = -((p:ℝ)/((p:ℝ)-1)) := by
  rw [diffC_step hp 1,coeffpow hp (by decide),pow_one,pow_one,coeffp hp]
  ring

lemma diffC_end (hp : p.Prime) (hk : 3 ≤ k) : diffC (p^k) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3+j = (2+j)+1 by omega,diffC_step hp,coeffpow hp (by omega),coeffpow hp (by omega)]
  ring

#print axioms expand
#print axioms diffC_second
#print axioms diffC_end

end ZwsAudit.Strip
end
