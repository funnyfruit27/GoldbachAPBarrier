import ZwsCheckPrimeMarkSharpParams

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

def meshStep (X s : ℕ) := X/s+1
def meshNode (X s j : ℕ) := j*meshStep X s
def meshPin (X : ℕ) := 2*X/3+1

lemma mesh_mul (hs : 1 ≤ s) :
    X < s*meshStep X s ∧ s*meshStep X s ≤ X+s := by
  unfold meshStep
  have h := Nat.mod_add_div X s
  have i := Nat.mod_lt X hs
  rw [Nat.mul_add,mul_one]
  omega

lemma mesh_small (hs : 100 ≤ s) (hx : s ≤ X) : 50*meshStep X s ≤ X := by
  have h := (mesh_mul (X:=X) (by omega : 1 ≤ s)).2
  have u := Nat.mul_le_mul_right (meshStep X s) hs
  omega

lemma mesh_bracket (hs : 1 ≤ s) (ht : t ≤ 2*X) : ∃ j, j+1 < 2*s+2 ∧
    meshNode X s j ≤ t ∧ t ≤ meshNode X s (j+1) ∧
    meshNode X s (j+1) = meshNode X s j + meshStep X s := by
  let d := meshStep X s
  have hd : 0 < d := Nat.succ_pos _
  have h : t < 2*s*d := by
    have hv : X < s*d := (mesh_mul (X:=X) hs).1
    rw [mul_assoc]
    omega
  have hk := (Nat.div_lt_iff_lt_mul hd).2 h
  have hj := Nat.div_mul_le_self t d
  have hr := Nat.mod_lt t hd
  have hv := Nat.mod_add_div t d
  rw [mul_comm d] at hv
  refine ⟨t/d,by omega,hj,?_,?_⟩
  · change t ≤ (t/d+1)*d
    rw [Nat.add_mul,one_mul]
    omega
  unfold meshNode
  rw [Nat.add_mul,one_mul]

def Surrounds (n y : ℕ) : Prop := n ≤ 3*y ∧ y ≤ n-2

lemma mesh_inside (hs : 100 ≤ s) (hx : s ≤ X) (hn : X ≤ n) (hu : n ≤ 2*X)
    (ha : start n ≤ t) (hb : t ≤ stop n) (hl : meshNode X s j ≤ t)
    (hr : t ≤ meshNode X s (j+1))
    (hd : meshNode X s (j+1) = meshNode X s j + meshStep X s) :
    Surrounds n (meshPin X) ∧ Surrounds n (meshNode X s j) ∧ Surrounds n (meshNode X s (j+1)) := by
  have hm := mesh_small hs hx
  unfold Surrounds meshPin
  unfold start at ha
  unfold stop at hb
  omega

lemma mesh_frame (hn : 16 ≤ n) (hl : 8 ≤ log n) (hv : Surrounds n v) (hw : Surrounds n w) :
    Frame n (min v w) (max v w) := by
  unfold Surrounds at hv hw
  exact ⟨hn,hl,by omega,by omega,by omega⟩

#print axioms mesh_mul
#print axioms mesh_small
#print axioms mesh_bracket
#print axioms mesh_inside
#print axioms mesh_frame

end ZwsAudit.PrimeMark
end
