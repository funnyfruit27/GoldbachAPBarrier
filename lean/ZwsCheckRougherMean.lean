import ZwsCheckRougherHcost

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {f : ℕ → ℝ}

theorem Colors.moment (hf : Colors f) (hn : 1 ≤ n) (M Q : ℕ) :
    ∑ m ∈ Icc 1 n, (f (m.gcd M) - stencil Q (mask M Q f) m)^2 ≤
      n * (price n (heavy M Q) * envelope n ^ 2) :=
  (sum_le_sum fun _ hm => hf.square (mem_Icc.mp hm).1 _ _).trans
    (weighted_tau hn _ (heavy_nn _ _))

lemma reflect_mean (hs : U ⊆ Ioo 0 n) (v : ℕ → ℝ) :
    ∑ p ∈ U, v (n-p)^2 ≤ ∑ m ∈ Icc 1 n, v m^2 := by
  have hi : Set.InjOn (fun p => n-p) U := by
    intro p hp q hq hh
    have := mem_Ioo.mp (hs hp)
    have := mem_Ioo.mp (hs hq)
    dsimp at hh
    omega
  have hsub : U.image (fun p => n-p) ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have := mem_Ioo.mp (hs hp)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  exact le_trans (le_of_eq (sum_image (f:=fun m => v m^2) hi).symm)
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))

def baseValue (n Q p : ℕ) := profile Q p * log (n-p:ℕ)

theorem base_mean (h : Ready n Q C T) (hs : U ⊆ Ioo 0 n) :
    ∑ p ∈ U, baseValue n Q p^2 ≤ 4356 * n * envelope n ^ 12 := by
  have hx : U ⊆ Icc 1 n := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_Ioo.mp (hs hp)).1,(mem_Ioo.mp (hs hp)).2.le⟩
  have hu : ∑ p ∈ U, tau p ^ 2 ≤ n * envelope n ^ 4 :=
    (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)).trans (square_tau h.pos)
  have hv := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4356 * envelope n ^ 8)
  refine le_trans ?_ (hv.trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hh := mem_Icc.mp (hx hp)
  have h1 := point_profile h.pos h.startQ h.limit hh.1 hh.2
  have h2 : log (n-p:ℕ) ≤ envelope n := (log_order (Nat.sub_le _ _)).trans (log_env _)
  have := env_nn n
  have := tau_nn p
  rw [← sq_abs,baseValue,abs_mul,abs_of_nonneg (log_nn _)]
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul h1 h2 (log_nn _) (by positivity)) 2).trans_eq (by ring)

#print axioms Colors.moment
#print axioms reflect_mean
#print axioms base_mean

end ZwsAudit.Rougher
end
