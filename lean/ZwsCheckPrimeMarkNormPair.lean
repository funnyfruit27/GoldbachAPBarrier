import ZwsCheckPrimeMarkRamMain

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

variable {ι κ : Type} {P : DivForm ι} {R : DivForm κ}

def DivForm.pair (P : DivForm ι) (R : DivForm κ) : DivForm (ι × κ) where
  pool := P.pool ×ˢ R.pool
  freq z := (P.freq z.1).lcm (R.freq z.2)
  amp z := P.amp z.1 * R.amp z.2
  pos _ h := Nat.lcm_pos (P.pos _ (mem_product.mp h).1) (R.pos _ (mem_product.mp h).2)

lemma DivForm.pair_eval (P : DivForm ι) (R : DivForm κ) (r : ℕ) :
    (P.pair R).evalAt r = P.evalAt r * R.evalAt r := by
  simp only [DivForm.pair,DivForm.evalAt,sum_product]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hh : divides ((P.freq i).lcm (R.freq j)) r =
      divides (P.freq i) r * divides (R.freq j) r := lcm_link (P.freq i,R.freq j) r
  rw [hh]
  ring

lemma rate_zero (e d : ℕ) : Coupled.rate 0 e d = ((d.lcm e:ℕ):ℝ)⁻¹ := by
  simp [Coupled.rate,Nat.lcm_comm]

lemma DivForm.pair_avg (P : DivForm ι) (R : DivForm κ) :
    (P.pair R).avg = P.dual R 0 := by
  simp only [DivForm.avg,DivForm.pair,sum_product,DivForm.dual,rate_zero]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma DivForm.pair_within (hp : P.within D) (hr : R.within E) :
    (P.pair R).within (D*E) := by
  intro z hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  exact (Nat.lcm_le_mul (hm:=P.pos _ ha) (hn:=R.pos _ hb)).trans
    (Nat.mul_le_mul (hp _ ha) (hr _ hb))

def DivForm.single (D : ℕ) (u : ℕ → ℝ) : DivForm ℕ :=
  ⟨Icc 1 D,id,u,fun _ h => (mem_Icc.mp h).1⟩

lemma DivForm.single_within (D : ℕ) (u : ℕ → ℝ) :
    (DivForm.single D u).within D := fun _ h => (mem_Icc.mp h).2

lemma DivForm.single_eval (D : ℕ) (u : ℕ → ℝ) (r : ℕ) :
    (DivForm.single D u).evalAt r = stencil D u r := rfl

lemma DivForm.single_unit (hD : 1 ≤ D) (u : ℕ → ℝ) :
    (DivForm.single D u).evalAt 1 = u 1 := by
  rw [single_eval,stencil_apply (by decide : 0 < 1)]
  simp [hD]

#print axioms DivForm.pair_eval
#print axioms rate_zero
#print axioms DivForm.pair_avg
#print axioms DivForm.pair_within
#print axioms DivForm.single_within
#print axioms DivForm.single_eval
#print axioms DivForm.single_unit

end ZwsAudit.PrimeMark
end
