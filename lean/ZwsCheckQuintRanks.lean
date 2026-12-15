import ZwsCheckQuintParity

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma cap_eq (d m : ℕ) :
    cap d m ^ 5 = 32 * quintic (1/2 - Wave.len m d) := by
  have e : 1 - 2 * log d / log m = 2 * (1/2 - Wave.len m d) := by rw [Wave.len];ring
  rw [cap,e,quintic]
  by_cases h : 0 ≤ 1/2 - Wave.len m d
  · rw [max_eq_right h, max_eq_right (mul_nonneg (by norm_num) h)]
    ring
  have hh := le_of_not_ge h
  rw [max_eq_left hh,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh)]
  norm_num

lemma via_wave (hm : m ≠ 0) :
    pulse5 m = 32 * log m * Wave.diff quintic (Wave.lengths m m) (1/2) := by
  rw [pulse5,Wave.diff_moebius _ _ hm,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [form,cap_eq]
  change mob d * (log m * (32 * quintic (1/2-Wave.len m d))) =
    32*log m*(mob d * quintic (1/2-Wave.len m d))
  ring

theorem on_prime (hp : m.Prime) : pulse5 m = log m := by
  have h : 0 < log m := log_pos (by exact_mod_cast hp.one_lt)
  have he : Wave.len m m = 1 := div_self h.ne'
  rw [via_wave hp.ne_zero,Wave.lengths_prime hp,he]
  simp only [Wave.diff,quintic]
  norm_num
  ring

lemma packed (hm : 1 < m) (hs : Squarefree m) (ho : Odd (factors m)) :
    pulse5 m = 16 * log m * Wave.diff poly5 (Wave.lengths m m) ((Wave.lengths m m).sum/2) := by
  have h : 0 < log m := log_pos (by exact_mod_cast hm)
  have he : (Wave.lengths m m).sum = 1 := by
    rw [Center.sum_eq m hs,coordinate,div_self h.ne']
  have hh : Odd (Wave.lengths m m).length := by rwa [rank_eq m hs]
  rw [via_wave hs.ne_zero,odd5 hh,he]
  ring

lemma skip_odd (hm : 1 < m) (hs : Squarefree m) (ho : Odd (factors m)) (hr : 7 ≤ factors m) :
    pulse5 m = 0 := by
  rw [packed hm hs ho,annihilation (by rw [rank_eq m hs];omega),mul_zero]

theorem five_score (hm : 1 < m) (hs : Squarefree m) (hr : factors m = 5) :
    pulse5 m = 1920 * log m * (Wave.lengths m m).prod := by
  rw [packed hm hs (by rw [hr];decide),five_case (by rw [rank_eq m hs,hr])]
  ring

#print axioms via_wave
#print axioms on_prime
#print axioms skip_odd
#print axioms five_score

end ZwsAudit.Quint
end
