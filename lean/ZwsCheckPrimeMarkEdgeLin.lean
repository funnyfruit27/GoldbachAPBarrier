import ZwsCheckPrimeMarkEdgeCoeff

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

def edgeA (Q d : ℕ) : ℝ := (atomCoef (8*Q) d - atomCoef Q d) / gap Q
def edgeB (Q d : ℕ) : ℝ := atomCoef Q d - edgeA Q d * Tune.levelSum Q

def leanProfile (Q D p : ℕ) : ℝ :=
  stencil D (edgeA Q) p * log p + stencil D (edgeB Q) p

def leanRatio (Q D p : ℕ) : ℝ :=
  stencil D (edgeA Q) p + stencil D (edgeB Q) p * invLog p

lemma edge_unit (hq : 1 ≤ Q) : edgeA Q 1 = 1 ∧ edgeB Q 1 = 0 := by
  have hg : 0 < gap Q := lt_of_lt_of_le (by norm_num) (gap_lower hq)
  have hh : edgeA Q 1 = 1 := by
    rw [edgeA,atom_unit,atom_unit]
    exact div_self hg.ne'
  rw [edgeB,hh,atom_unit,one_mul,sub_self]
  exact ⟨rfl,rfl⟩

lemma full_profile (Q p : ℕ) :
    leanProfile Q (8*Q) p = Tune.profile Q p := by
  rw [Tune.profile,factor_stencil (by omega : Q ≤ 8*Q),factor_stencil le_rfl]
  simp only [leanProfile,Tune.blend,stencil,sum_mul,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold edgeB edgeA
  ring

lemma lean_ratio (hp : 1 ≤ log p) (Q D : ℕ) :
    leanRatio Q D p = leanProfile Q D p / log p := by
  rw [leanRatio,invLog,max_eq_right hp,leanProfile,add_div,
    mul_div_cancel_right₀ _ (by linarith : log p ≠ 0),div_eq_mul_inv]

def onEdge (Q D p : ℕ) : Prop :=
  ∃ d ∈ Ioc D (8*Q), d ∣ p

lemma stencil_stays (hd : D ≤ 8*Q) (hp : ¬ onEdge Q D p) (v : ℕ → ℝ) :
    stencil D v p = stencil (8*Q) v p := by
  refine sum_subset (Icc_subset_Icc_right hd) ?_
  intro d h1 h2
  have hv : ¬ d ∣ p := fun h => hp ⟨d,mem_Ioc.mpr
    ⟨lt_of_not_ge (fun hu => h2 (mem_Icc.mpr ⟨(mem_Icc.mp h1).1,hu⟩)),(mem_Icc.mp h1).2⟩,h⟩
  simp [divides,hv]

lemma away_profile (hd : D ≤ 8*Q) (hp : ¬ onEdge Q D p) :
    leanProfile Q D p = Tune.profile Q p := by
  rw [← full_profile,leanProfile,leanProfile,stencil_stays hd hp,stencil_stays hd hp]

#print axioms edge_unit
#print axioms full_profile
#print axioms lean_ratio
#print axioms stencil_stays
#print axioms away_profile

end ZwsAudit.PrimeMark
end
