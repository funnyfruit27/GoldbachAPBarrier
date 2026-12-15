import ZwsCheckPrimeMarkGuardOrtho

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

variable [NeZero M] {𝒟 : ℕ → Prop} {a : ZMod M → ℝ}

lemma tracks_unit_test (h : Tracks 𝒟 L a) [NeZero d] (hd : d ∣ M) (hc : 𝒟 d)
    (f : ZMod d → ℝ) :
    (∑ u : (ZMod M)ˣ, (1-a u)*unitProbe hd f u) =
      (1-(L*unitFraction M)⁻¹)*∑ u : (ZMod M)ˣ, unitProbe hd f u := by
  have hu := h.2 d hd hc f
  rw [chance_units] at hu
  have hv : (∑ x : ZMod M, a x*f (ZMod.castHom hd (ZMod d) x)) =
      ∑ u : (ZMod M)ˣ, a u*unitProbe hd f u := by
    unfold unitProbe
    rw [← sum_unit_only (M:=M) (fun x => a x * f (ZMod.castHom hd (ZMod d) x))]
    refine sum_congr rfl fun x _ => ?_
    split
    · rfl
    next hx => rw [h.1 _ hx,zero_mul]
  rw [hv] at hu
  unfold unitProbe at hu ⊢
  simp only [sub_mul,one_mul,sum_sub_distrib,hu]

lemma mode_meter (n : ℕ) (h : Tracks 𝒟 L a) (ht : ∀ d, 1 ≤ d → d ≤ R*R → 𝒟 d)
    (hU : U ∈ guardFamily M.primeFactors R) (hV : V ∈ guardFamily M.primeFactors R) :
    (∑ u : (ZMod M)ˣ, (1-a u)*(guardMode n U (twinVal n u) * guardMode n V (twinVal n u))) =
      (1-(L*unitFraction M)⁻¹)*
       ∑ u : (ZMod M)ˣ, guardMode n U (twinVal n u) * guardMode n V (twinVal n u) := by
  let d := (modulus U).lcm (modulus V)
  have hu := mem_powerset.mp (mem_filter.mp hU).1
  have hv := mem_powerset.mp (mem_filter.mp hV).1
  have hs (q) (hq : q ∈ U) := Nat.prime_of_mem_primeFactors (hu hq)
  have hw (q) (hq : q ∈ V) := Nat.prime_of_mem_primeFactors (hv hq)
  have hd : d ∣ M := Nat.lcm_dvd
    ((mod_dvd hs).mpr fun _ hp => Nat.dvd_of_mem_primeFactors (hu hp))
    ((mod_dvd hw).mpr fun _ hp => Nat.dvd_of_mem_primeFactors (hv hp))
  have h0 := Nat.pos_of_dvd_of_pos hd (NeZero.pos M)
  let _ : NeZero d := ⟨h0.ne'⟩
  have hl : d ≤ R*R := (Nat.lcm_le_mul (mod_pos hs) (mod_pos hw)).trans
    (Nat.mul_le_mul (mem_filter.mp hU).2 (mem_filter.mp hV).2)
  have hu' (q) (hq : q ∈ U) : q ∣ d :=
    (dvd_prod_of_mem (fun p => p) hq).trans (Nat.dvd_lcm_left ..)
  have hv' (q) (hq : q ∈ V) : q ∣ d :=
    (dvd_prod_of_mem (fun p => p) hq).trans (Nat.dvd_lcm_right ..)
  let f (x : ZMod d) := guardMode n U ((n:ZMod d)-x).val * guardMode n V ((n:ZMod d)-x).val
  simp_rw [twinVal,guardMode_project hd hu',guardMode_project hd hv']
  exact tracks_unit_test h hd (ht d h0 hl) f

#print axioms tracks_unit_test
#print axioms mode_meter

end ZwsAudit.PrimeMark
end
