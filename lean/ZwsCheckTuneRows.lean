import ZwsCheckTuneCost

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

def leftDiff (n Q p : ℕ) :=
  ZwsAudit.theta p * factor Q (n-p) - truncSigma n Q

lemma left_exact (n Q : ℕ) (p : ℕ) :
    leftDiff n Q p = block Q (fun d => residual n d p) := by
  rw [leftDiff,factor,← block_mixed,block_scale,block_sub]
  congr 1
  funext d
  unfold Quint.residual sample ZwsAudit.theta logWeight
  split_ifs <;> simp_all

theorem left_bound (hw : Frame n a b) (hc : 0 ≤ C) (hr : GoodRows n a b C)
    (hQ : Q ≤ a) (ha : a ≤ j) (hb : j ≤ b) :
    |∑ p ∈ Ioc a j, leftDiff n Q p| ≤ Q * envelope n ^ 2 * C := by
  have hs := hw.large
  have hx : Q ≤ n := hQ.trans (hw.sorted.trans hw.ab.2.2)
  simp_rw [left_exact]
  rw [block_swap Q (Ioc a j) (fun p d => residual n d p)]
  refine block_bound (by omega) hx hc fun d hd => ?_
  rw [first_rows ha]
  exact hr j ha hb d (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hQ)

def pairDiff (n X Y p : ℕ) :=
  factor X (n-p) * factor Y p - truncSigma n (min X Y)

lemma pair_exact (n X Y p : ℕ) :
    pairDiff n X Y p = block X (fun e => block Y (fun d => Coupled.delta n e d p)) := by
  rw [pairDiff,← block_crt,mul_comm,factor,factor,block_scale,block_sub]
  apply congrArg (block X)
  funext e
  rw [mul_comm,block_scale,block_sub]
  apply congrArg (block Y)
  funext d
  simp only [Coupled.delta,pairMask]
  split_ifs <;> simp_all

theorem pair_bound (hn : 1 ≤ n) (ha : a ≤ b) (hb : b ≤ n) (hx : X ≤ n) (hy : Y ≤ n) :
    |∑ p ∈ Ioc a b, pairDiff n X Y p| ≤ X * envelope n ^ 2 * (Y * envelope n ^ 2 * 2) := by
  simp_rw [pair_exact]
  rw [block_swap X (Ioc a b) (fun p e => block Y (fun d => Coupled.delta n e d p))]
  refine block_bound hn hx (by positivity) (fun e he => ?_)
  rw [block_swap Y (Ioc a b) (fun p d => Coupled.delta n e d p)]
  exact block_bound hn hy (by norm_num) fun _ hd =>
    crt_count (mem_Icc.mp he).1 (mem_Icc.mp hd).1 ha hb

#print axioms left_exact
#print axioms left_bound
#print axioms pair_exact
#print axioms pair_bound

end ZwsAudit.Tune
end
