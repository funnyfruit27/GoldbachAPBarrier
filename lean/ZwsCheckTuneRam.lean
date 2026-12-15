import ZwsCheckWindowsMain
import ZwsCheckZeroEuler
import ZwsCheckZeroPointwise

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def raw (q : ℕ) (f : ℕ → ℝ) := ∑ d ∈ q.divisors, mob (q/d) * f d

theorem invert {f g : ℕ → ℝ} :
    (∀ i > 0, ∑ d ∈ i.divisors, f d = g i) ↔ (∀ i > 0, raw i g = f i) := by
  rw [ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq]
  exact forall_congr' fun i => forall_congr' fun _ => by
    rw [Nat.sum_divisorsAntidiagonal' (fun x y => (μ x:ℝ) * g y)]
    rfl

def ram (n q : ℕ) := (ramanujanSum q (-(n:ℤ))).re

def hits (n k : ℕ) : ℝ := if k ∣ n then k else 0

theorem ram_eq (n : ℕ) (hq : 1 ≤ q) :
    raw q (hits n) = ram n q := by
  have hg := Nat.gcd_pos_of_pos_right n hq
  have hh : (q.divisors.filter fun d => d ∣ n) = (n.gcd q).divisors := by
    ext k
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,hg.ne'⟩,fun h => ⟨⟨h.1.2,by omega⟩,h.1.1⟩⟩
  rw [ram,ramanujanSum_eq_sum_divisors hq,Int.natAbs_neg,Int.natAbs_natCast,raw]
  simp only [hits,mul_ite,mul_zero,← sum_filter,hh,Complex.re_sum,Complex.mul_re,
    Complex.intCast_re,Complex.natCast_re,Complex.intCast_im,Complex.natCast_im,
    sub_zero,mob]

theorem ram_sum (n : ℕ) : ∀ i > 0, ∑ d ∈ i.divisors, ram n d = hits n i :=
  invert.mpr (fun _ hu => ram_eq n hu)

theorem gate_sum (n : ℕ) (he : 1 ≤ e) :
    ∀ d > 0, ∑ k ∈ d.divisors, (if k ∣ e then ram n k else 0) = hits n (e.gcd d) := by
  intro d hd
  have hg := Nat.gcd_pos_of_pos_left d he
  have hh : (d.divisors.filter fun k => k ∣ e) = (e.gcd d).divisors := by
    ext k
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,hg.ne'⟩,fun h => ⟨⟨h.1.2,by omega⟩,h.1.1⟩⟩
  rw [← sum_filter,hh,ram_sum n _ hg]

theorem single_sum (n q : ℕ) :
    ∀ e > 0, ∑ k ∈ e.divisors, (if k = q then ram n q else 0) =
      if q ∣ e then ram n q else 0 := by
  intro e he
  simp only [sum_ite_eq',Nat.mem_divisors,and_iff_left he.ne']

theorem orthogonal (n : ℕ) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    raw r (fun e => raw q (fun d => hits n (e.gcd d))) =
      if r = q then ram n q else 0 := by
  refine Eq.trans ?_ (invert.mp (single_sum n q) r hr)
  unfold raw
  exact sum_congr rfl fun e he => congrArg (fun x => mob (r/e) * x)
    (invert.mp (gate_sum n (Nat.pos_of_mem_divisors he)) q hq)

#print axioms invert
#print axioms ram_sum
#print axioms orthogonal

end ZwsAudit.Tune
end
