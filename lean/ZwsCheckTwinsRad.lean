import ZwsCheckTwinsPeak

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def radical (p : ℕ) := modulus p.primeFactors

lemma rad_sub (hd : d ∣ p) (hp : 0 < p) : d.primeFactors ⊆ p.primeFactors := by
  intro q hq
  obtain ⟨hf,hu,_⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.mem_primeFactors.mpr ⟨hf,dvd_trans hu hd,hp.ne'⟩

lemma rad_positive (p : ℕ) : 1 ≤ radical p :=
  mod_pos (fun _ hp => Nat.prime_of_mem_primeFactors hp)

lemma rad_dvd (hd : d ∣ p) (hp : 0 < p) (hs : Squarefree d) : d ∣ radical p := by
  have hh : radical d ∣ radical p := prod_dvd_prod_of_subset _ _ _ (rad_sub hd hp)
  rwa [show radical d = d from Nat.prod_primeFactors_of_squarefree hs] at hh

lemma rad_factor (hp : 0 < p) (X : ℕ) : factor X p = factor X (radical p) := by
  rw [factor,factor,block,block]
  refine sum_congr rfl fun q _ => sum_congr rfl fun d _ => ?_
  by_cases hs : Squarefree d
  · have hf : d ∣ p ↔ d ∣ radical p :=
      ⟨fun hd => rad_dvd hd hp hs,fun hd => dvd_trans hd (Nat.prod_primeFactors_dvd p)⟩
    simp [hf]
  have hf : mob d = 0 := by
    rw [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs];simp
  simp [weight,hf]

theorem rad_tau (hp : 0 < p) : tau (radical p) ≤ (2:ℝ)^num p := by
  have he : (radical p).divisors ⊆ p.primeFactors.powerset.image modulus := by
    intro d hd
    have hh := Nat.dvd_of_mem_divisors hd
    have hv := (Nat.squarefree_prod_primeFactors p).squarefree_of_dvd hh
    exact mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr
      (rad_sub (dvd_trans hh (Nat.prod_primeFactors_dvd p)) hp),
      Nat.prod_primeFactors_of_squarefree hv⟩
  have h1 := (card_le_card he).trans card_image_le
  rw [card_powerset] at h1
  unfold tau num
  exact_mod_cast h1

#print axioms rad_factor
#print axioms rad_tau

end ZwsAudit.Twins
end
