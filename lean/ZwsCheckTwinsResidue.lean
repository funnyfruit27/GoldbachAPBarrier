import ZwsCheckTwinsSample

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

lemma avoiding (hr : beyond z m) : m.Coprime (selbergPrimeProd z) := by
  refine Nat.coprime_of_dvd fun r hp hd hs => ?_
  have hh := hr r hp hd
  exact (Nat.not_le.mpr hh) (Nat.cast_le.mp ((prime_dvd_selbergPrimeProd_iff hp).mp hs))

theorem line_rem (hm : 1 ≤ m) (hr : beyond z m) (hd : d ∣ selbergPrimeProd z) (h c : ℕ) :
    |(lineSieve h m c z).rem d| ≤ 5*d := by
  have hq := (selbergPrimeProd_squarefree z).squarefree_of_dvd hd
  have h1 := compare_roots hm (Nat.pos_of_ne_zero hq.ne_zero) ((avoiding hr).coprime_dvd_right hd) c h
  rw [← line_mult h m c z d,← full_mult h z d] at h1
  have h2 := (abs_goldbachSieve_rem_le h z hq).trans (goldbachOmega_le_self h hq)
  have h3 : |(goldbachSieve h z).rem d / m| ≤ d := by
    rw [abs_div,Nat.abs_cast]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (h2.trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hm : (1:ℝ) ≤ m)))
  have he : (lineSieve h m c z).rem d =
      ((lineSieve h m c z).multSum d - (goldbachSieve h z).multSum d / m) +
      (goldbachSieve h z).rem d / m := by
    rw [BoundingSieve.rem,BoundingSieve.rem]
    change _ - (goldbachSieve h z).nu d * ((h:ℝ)/m) =
      _ + ((goldbachSieve h z).multSum d - (goldbachSieve h z).nu d * (h:ℝ)) / m
    ring
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add h1 h3).trans_eq (by ring))

lemma line_survive (hU : U ⊆ path h m c) (hs : ∀ p ∈ U, beyond z p ∧ beyond z (2*h-p)) :
    (U.card:ℝ) ≤ (lineSieve h m c z).siftedSum := by
  rw [siftedSum_eq_card_of_weights_one (fun _ => rfl)]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (foot h) ?_ ((foot_inj h).mono ?_)
  · intro p hp
    obtain ⟨ha,hb⟩ := hs p hp
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hU hp),
      ((avoiding ha).mul_left (avoiding hb)).symm⟩
  exact fun _ hp => (mem_filter.mp (hU hp)).1

#print axioms avoiding
#print axioms line_rem
#print axioms line_survive

end ZwsAudit.Twins
end
