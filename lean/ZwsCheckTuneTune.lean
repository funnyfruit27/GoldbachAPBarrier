import ZwsCheckTuneRows

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def blend (Q m : ℕ) (x y : ℝ) :=
  x + (y - x) * ((log m - levelSum Q) / gap Q)

def profile (Q m : ℕ) := blend Q m (factor Q m) (factor (8*Q) m)
def rest (Q m : ℕ) := profile Q m - ZwsAudit.theta m

theorem profile_prime (hq : 1 ≤ Q) (hp : Nat.Prime p) (hu : 8*Q < p) :
    profile Q p = log p := by
  have hg : 0 < gap Q := lt_of_lt_of_le (by norm_num) (gap_lower hq)
  rw [profile,at_prime hp (by omega),at_prime hp hu,blend]
  change levelSum Q + gap Q * ((log p - levelSum Q) / gap Q) = log p
  field_simp
  ring

theorem rest_formula (hq : 1 ≤ Q) (hu : 8*Q < p) :
    rest Q p = if Nat.Prime p then 0 else profile Q p := by
  by_cases hp : Nat.Prime p
  · rw [rest,profile_prime hq hp hu,ZwsAudit.theta,ite_eq_left hp,ite_eq_left hp,sub_self]
  rw [rest,ZwsAudit.theta,ite_eq_right hp,ite_eq_right hp,sub_zero]

lemma blend_affine (Q m : ℕ) (x y c d : ℝ) :
    blend Q m (c*x-d) (c*y-d) = c * blend Q m x y - d := by
  unfold blend
  ring

def stable (a b : ℕ) (f : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ j : ℕ, a ≤ j → j ≤ b → |∑ p ∈ Ioc a j, f p| ≤ C

variable {f g : ℕ → ℝ}

lemma stable.weaken (h : stable a b f C) (hc : C ≤ L) : stable a b f L :=
  fun j ha hb => (h j ha hb).trans hc

lemma stable.sub (hf : stable a b f C) (hg : stable a b g L) :
    stable a b (fun p => f p - g p) (C+L) := by
  intro j ha hb
  rw [sum_sub_distrib]
  exact (abs_sub ..).trans (add_le_add (hf j ha hb) (hg j ha hb))

lemma log_order : Monotone (fun i : ℕ => log i) := by
  intro i j h
  rcases Nat.eq_zero_or_pos i with h0|h0
  · simp only [h0,Nat.cast_zero,log_zero]
    exact log_nn _
  exact log_le_log (by positivity) (by exact_mod_cast h)

def partialLog (n b : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ {a : ℕ} {D : ℝ} {f : ℕ → ℝ}, 0 ≤ D → stable a b f D →
    stable a b (fun i => f i * log (u i)) (D * (2 * log n))

lemma descending (n b : ℕ) : partialLog n b (fun i => n-i) := by
  intro a D f hd h j ha hb
  have hw : Antitone (fun p : ℕ => log (n-p : ℕ)) :=
    fun _ _ h' => log_order (Nat.sub_le_sub_left h' _)
  refine (Quint.abel (f:=f) (C:=D) ha hw (fun _ => log_nn _)
    (fun k h1 h2 => h k h1 (h2.trans hb))).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((show log (n-(a+1):ℕ) ≤ log n from log_order (Nat.sub_le ..)).trans
      (by linarith only [log_nn n])) hd

#print axioms profile_prime
#print axioms rest_formula
#print axioms descending

end ZwsAudit.Tune
end
