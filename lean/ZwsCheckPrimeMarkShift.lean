import ZwsCheckPrimeMarkMertens

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def links (Q D E t : ℕ) := (later E Q).filter fun r => D < t*r ∧ t*r ≤ Q
def ridge (Q D E t : ℕ) := ∑ r ∈ links Q D E t, (r:ℝ)⁻¹

lemma link_iff (ht : 0 < t) :
    r ∈ links Q D E t ↔ r.Prime ∧ E < r ∧ D < t*r ∧ t*r ≤ Q := by
  simp only [links,mem_filter,in_later]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2.1,(Nat.le_mul_of_pos_left r ht).trans h.2.2.2⟩,h.2.2⟩⟩

lemma link_eq (ht : 0 < t) (Q D E : ℕ) :
    links Q D E t = later (max E (D/t)) (Q/t) := by
  ext r
  rw [link_iff ht,in_later,max_lt_iff,Nat.div_lt_iff_lt_mul ht,Nat.le_div_iff_mul_le ht,
    mul_comm r t]
  tauto

theorem hill :
    ∃ C : ℝ, 0 < C ∧ ∀ {D Q E t : ℕ}, 1 ≤ D → D ≤ Q → 4 ≤ E → 0 < t →
      log E * ridge Q D E t ≤ log Q - log D + C := by
  obtain ⟨C,hc,h⟩ := interval_mass
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2*C+log 2,by positivity,?_⟩
  intro D Q E t hd hq he ht
  let u := max E (D/t)
  have hu : 4 ≤ u := he.trans (le_max_left ..)
  have hx := log_order hq
  by_cases hy : u ≤ Q/t
  · have ha : D ≤ (2*u)*t := by
      have hb : D < (D/t+1)*t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
      exact hb.le.trans (Nat.mul_le_mul_right _ (by unfold u;omega))
    have hb : (Q/t:ℕ)*D ≤ Q * (2*u) := by
      refine (Nat.mul_le_mul_left _ ha).trans ?_
      rw [mul_comm (2*u),← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self Q t)
    have hf : 0 < Q/t := by omega
    have hg : log ((Q/t:ℕ)*D:ℕ) ≤ log (Q*(2*u):ℕ) := log_order hb
    have hQ : 1 ≤ Q := hd.trans hq
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity)] at hg
    rw [ridge,link_eq ht]
    refine (mul_le_mul_of_nonneg_right (log_order (le_max_left E (D/t)))
      (sum_nonneg (fun _ _ => by positivity))).trans ((h u _ hu hy).trans ?_)
    linarith only [hg]
  have hh : links Q D E t = ∅ := by
    rw [link_eq ht]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
      hy ((in_later.mp hr).2.1.le.trans (in_later.mp hr).2.2)
  rw [ridge,hh,sum_empty,mul_zero]
  linarith only [hc,hx,h2]

#print axioms link_iff
#print axioms link_eq
#print axioms hill

end ZwsAudit.PrimeMark
end
