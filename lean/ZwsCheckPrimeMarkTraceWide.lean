import ZwsCheckPrimeMarkTraceDual

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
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

lemma strip_card (hn : 1 ≤ n) : (central n).card ≤ n := by
  rw [Coupled.central_eq hn,Nat.card_Ioc,Coupled.stop]
  omega

lemma strip_theta_bound (h : frameAt n) (hp : p ∈ central n) :
    0 ≤ ZwsAudit.theta p ∧ ZwsAudit.theta p ≤ log n := by
  have hn : 1 ≤ n := (by have := h.large;omega)
  rw [Coupled.central_eq hn] at hp
  have hx := zone_window hn hp
  rw [ZwsAudit.theta]
  split <;> constructor <;> linarith only [h.high,hx.1,hx.2.1]

lemma factor_simple (D p : ℕ) : |factor D p| ≤ 16*D := by
  have hh := trace_bound (Q:=D) (f:=fun d => if d ∣ p then 1 else 0)
    (by norm_num : (0:ℝ) ≤ 1) (fun d _ => by split <;> norm_num)
  rwa [mul_one] at hh

lemma wide_cells (h : frameAt n) (hx : Coupled.start n < q) (B : ℕ) :
    (((central n).filter fun p => p ≡ B [MOD q]).card:ℝ) ≤ 5 := by
  have hn : 1 ≤ n := by have := h.large;omega
  have hq : 1 ≤ q := by omega
  have hh := Zero.count_interval hq h.sorted B
  have hc : Sieve.expected (Coupled.start n) (Coupled.stop n) ≤ 3*(q:ℝ) := by
    rw [Sieve.expected]
    have hl : ((Coupled.stop n:ℕ):ℝ) ≤ n := by exact_mod_cast h.ab.2.2
    have hu : (n:ℝ) ≤ 3*q := by exact_mod_cast h.lower.trans (Nat.mul_le_mul_left _ hx.le)
    linarith [Nat.cast_nonneg (α:=ℝ) (Coupled.start n)]
  have h1 := (div_le_iff₀ (by positivity : (0:ℝ)<q)).mpr hc
  rw [Coupled.central_eq hn]
  linarith only [h1,(abs_le.mp hh).2]

lemma wide_bound (h : frameAt n) (hx : Coupled.start n < q) (B D : ℕ) (hd : 1 ≤ D) :
    |gridResidue n ZwsAudit.theta (B:ZMod q) - stripMain n (B:ZMod q)| ≤
      5*(log n + 16*D) + traceLoss n D := by
  have hn : 1 ≤ n := by have := h.large;omega
  have hd' := trace_all hn hd q (by omega) (B:ZMod q)
  apply le_trans (abs_sub_le _ (gridResidue n (factor D) (B:ZMod q)) _) (add_le_add _ hd')
  have hh (w : ℕ → ℝ) : gridResidue n w (B:ZMod q) =
      ∑ p ∈ (central n).filter (fun p => p ≡ B [MOD q]), w p := by
    simp only [gridResidue,sum_filter,ZMod.natCast_eq_natCast_iff]
  rw [hh,hh,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  let U := (central n).filter (fun p => p ≡ B [MOD q])
  apply le_trans (b:=∑ _p ∈ U, (log n + 16*D))
  · refine sum_le_sum fun p hp => (abs_sub _ _).trans ?_
    have h0 := strip_theta_bound h (mem_filter.mp hp).1
    rw [abs_of_nonneg h0.1]
    exact add_le_add h0.2 (factor_simple ..)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (wide_cells h hx B)
    (add_nonneg (by linarith only [h.high]) (by positivity))

#print axioms strip_card
#print axioms strip_theta_bound
#print axioms factor_simple
#print axioms wide_cells
#print axioms wide_bound

end ZwsAudit.PrimeMark
end
