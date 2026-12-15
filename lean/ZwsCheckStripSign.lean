import ZwsCheckStripParam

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

def separated (Q R p : ℕ) : Prop :=
  ∀ d ∈ p.divisors, d ≤ Q*R → d*R ≤ Q

def plain (Q p : ℕ) :=
  ∑ d ∈ p.divisors, mob d * (if d ≤ Q then log p - log d else 0)

lemma per_close (hn : 1 ≤ n) (hq : 1 ≤ Q) (hx : 8*Q ≤ n)
    (hp : p ≤ n) (hr : 8 ≤ R)
    (h : separated Q R p) (hs : Squarefree p) (hb : beyond z p) (hz : 1 ≤ z)
    (ht : (tau p ^ 2 / z) * envelope n ≤ δ/2) (hu : 0 < δ)
    (hw : ∀ {d X : ℕ}, 0 < X → d*R ≤ X → 10*((d:ℝ)/X)^(1/4:ℝ)*reserve ≤ δ/2)
    (hd : d ∈ p.divisors) :
    |perDiv Q p d - (if d ≤ Q then log p - log d else 0)| ≤ 33*δ*envelope n := by
  have hd1 := Nat.pos_of_mem_divisors hd
  have hc : 8*Q ≤ Q*R := by rw [Nat.mul_comm];exact Nat.mul_le_mul_left Q hr
  by_cases hv : d ≤ Q*R
  · have hh := h d hd hv
    have hx1 : d ≤ Q := (Nat.le_mul_of_pos_right _ (by omega : 0<R)).trans hh
    rw [ite_eq_left hx1]
    refine div_blend hn hq (by omega) hp ?_
    intro X hX hY
    have hX1 : 0 < X := by omega
    have hd2 : beyond z d := fun q hq ha => hb q hq (dvd_trans ha (Nat.dvd_of_mem_divisors hd))
    refine (row_translate hX1 hd1 (hY.trans hx) hz hd2
      (hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))).trans ?_
    have h1 := pow_le_pow_left₀ (tau_nn _) (tau_order hd) 2
    have h2 := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg z))
      (env_nn n)).trans ht
    linarith only [add_le_add h2 (hw hX1 (hh.trans hX))]
  have h1 : Q < d := by omega
  have h2 : 8*Q < d := by omega
  have h3 := env_nn n
  simp [perDiv,blend,Nat.div_eq_of_lt h1,Nat.div_eq_of_lt h2,rowSum,not_le.mpr h1]
  positivity

theorem plain_close (hn : 1 ≤ n) (hq : 1 ≤ Q) (hx : 8*Q ≤ n) (hp : p ≤ n)
    (hr : 8 ≤ R) (h : separated Q R p) (hs : Squarefree p) (hb : beyond z p) (hz : 1 ≤ z)
    (ht : (tau p ^ 2 / z) * envelope n ≤ δ/2) (hu : 0 < δ)
    (hw : ∀ {d X : ℕ}, 0 < X → d*R ≤ X → 10*((d:ℝ)/X)^(1/4:ℝ)*reserve ≤ δ/2) :
    |profile Q p - plain Q p| ≤ tau p * (33*δ*envelope n) := by
  rw [recover (Nat.pos_of_ne_zero hs.ne_zero),plain,← sum_sub_distrib,tau,
    ← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _)).trans
    (per_close hn hq hx hp hr h hs hb hz ht hu hw hd)

#print axioms plain_close

end ZwsAudit.Strip
end
