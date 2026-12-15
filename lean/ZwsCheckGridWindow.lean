import ZwsCheckGridInterval

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g z : Fin k → ℕ} {D₀ : ℝ}

variable {X₀ : ℝ}


def mid (n : ℕ) (x : ℝ) := zone n (n-5*n/8) ((n-1)/2) ((n:ℝ)^x)
def samplesIn (n : ℕ) (x : ℝ) := (Box.cloud n x).image (fun p => n-p)

theorem mid_limit (hn : 2 ≤ n) : 2*((n-1)/2)<n := by omega

theorem in_mid (hw : Window n (n/2) (5*n/8)) (hx : 0 < x)
    (hp : p ∈ Box.cloud n x) :
    n-p ∈ mid n x ∧ p.Prime ∧ p ≤ n := by
  obtain ⟨ha,hs,_,_,hh⟩ := Flip.higher_range hw hx hp
  have hi := mem_Ioc.mp (mem_filter.mp ha).1
  obtain ⟨h1,_,_,h4⟩ := Hinge.inside hw ha
  have hn := hw.large
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    by omega,by omega,hs,fun q hq => ?_⟩,(mem_filter.mp ha).2,h4⟩
  have hq' : q ∈ (n-p).primeFactors := by
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList (by omega : n-p ≠ 0)).mp hq
    exact hpr.mem_primeFactors hd (by omega)
  exact (hh q hq').1.le

theorem sample_identity (hw : Window n (n/2) (5*n/8)) (hx : 0 < x)
    (F : ℕ → ℝ) :
    (∑ p ∈ Box.cloud n x, logWeight p * F (n-p)) =
      ∑ m ∈ samplesIn n x, F m * theta (n-m) := by
  have hi := fun p hp => in_mid hw hx (p:=p) hp
  rw [samplesIn,sum_image]
  · refine sum_congr rfl fun p hp => ?_
    rw [Nat.sub_sub_self (hi p hp).2.2,theta,ite_eq_left (hi p hp).2.1,mul_comm]
    rfl
  intro p hp q hq he
  have := (hi p hp).2.2
  have := (hi q hq).2.2
  dsimp at he
  omega

theorem sub_mid (hw : Window n (n/2) (5*n/8)) (hx : 0 < x) :
    samplesIn n x ⊆ mid n x := by
  intro m hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  exact (in_mid hw hx hp).1

#print axioms sample_identity
#print axioms sub_mid

end ZwsAudit.Grid
end
