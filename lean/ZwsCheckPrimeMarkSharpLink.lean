import ZwsCheckPrimeMarkSharpDual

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

theorem model_exact (Q n : ℕ) : PrimeMid.model Q n = Tune.factor Q n := by
  unfold PrimeMid.model Tune.factor Tune.block
  apply sum_congr rfl
  intro q hq
  have h1 := (mem_Icc.mp hq).1
  have hg := Nat.gcd_pos_of_pos_left n h1
  have hh : (q.divisors.filter fun d => d ∣ n) = (q.gcd n).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,hg.ne'⟩, fun h => ⟨⟨h.1.1,by omega⟩,h.1.2⟩⟩
  rw [PrimeMid.ram,Int.natAbs_natCast, ← hh,mul_sum,sum_div]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [Tune.weight_eq (mem_filter.mp hd).1, Tune.normal, Balance.mob, Balance.mob]
  ring

def sharpMass (n a b : ℕ) := ∑ p ∈ Ioc a b, pairValue n p

lemma window_exact (hb : b < n) (hn : n ≤ 3*X) :
    PrimeWindow.conv X (PrimeWindow.mask a b) (fun i => PrimeMid.w i - PrimeMid.model Q i) n =
      sharpMass n a b - ((b-a:ℕ):ℝ)*truncSigma n Q -
          ∑ p ∈ Ioc a b, leftDiff n Q p := by
  rw [PrimeWindow.on_window hb hn]
  simp only [leftDiff,sharpMass,pairValue,mul_sub,model_exact,sum_sub_distrib,
    show PrimeMid.w = ZwsAudit.theta from rfl,sum_const,nsmul_eq_mul,Nat.card_Ioc]
  ring

#print axioms model_exact
#print axioms window_exact

end ZwsAudit.PrimeMark
end
