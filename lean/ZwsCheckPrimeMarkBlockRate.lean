import ZwsCheckPrimeMarkBlock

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

def rent (n X p : ℕ) (A W : Finset ℕ) (r : ℕ) :=
  if rented n X (modulus A*r*modulus W) p then ((16:ℝ)⁻¹)^(A.card+W.card) else 0

def revenue (n z X D p : ℕ) :=
  ∑ A ∈ (later z n).powerset, ∑ W ∈ (later z n).powerset,
    ∑ r ∈ links (standard n) D X (modulus A), rent n X p A W r

lemma rent_nn (n X p : ℕ) (A W : Finset ℕ) (r : ℕ) : 0 ≤ rent n X p A W r := by
  unfold rent
  split
  · positivity
  exact le_rfl

lemma revenue_nn (n z X D p : ℕ) : 0 ≤ revenue n z X D p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => rent_nn ..

lemma high_revenue (hg : Twins.both n z p) (hs : Squarefree p) (hb : num p ≤ B)
    (hx : 0 < X) (ht : X^B ≤ D) (hD : D ≤ standard n)
    (hd : d ∣ p) (hu : D < d) (hm : d ≤ standard n) :
    1 ≤ (16:ℝ)^B * revenue n z X D p := by
  have hq : (standard n)^4 ≤ n := by rw [std_cut];exact (brackets n 2).1
  obtain ⟨A,ha,W,hw,r,hr,hc,hv⟩ := block_found hg hs hb hx ht hD hq hd hu hm
  have h1 : rent n X p A W r ≤ revenue n z X D p := by
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => rent_nn ..) ha)
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => rent_nn ..) hw)
    exact single_le_sum (fun _ _ => rent_nn ..) hr
  rw [rent,ite_eq_left hv,inv_pow] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (16:ℝ)^B))
  rw [← div_eq_mul_inv,one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) hc

#print axioms rent_nn
#print axioms revenue_nn
#print axioms high_revenue

end ZwsAudit.PrimeMark
end
