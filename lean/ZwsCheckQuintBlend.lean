import ZwsCheckQuintCheap

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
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

variable {A₀ K₀ : ℝ}

def ratio (n d : ℕ) := √(n:ℝ) / d
def billRow (n a b d : ℕ) :=
  AP n (samples a b) logWeight d - expected a b * localMass n d

def major (C : ℝ) (n d : ℕ) :=
  C * √(n:ℝ) * log n * √(log n) * quarter (ratio n d)^2

lemma sweep_bound (hw : Window n a b) (hc : Cheap n C) (h1 : 1 ≤ d) (h2 : d ≤ n) :
    |billRow n a b d| ≤ (1+C) * ((n:ℝ)/d) * log n := by
  obtain ⟨hm,hd⟩ := mass_bound hc h1 h2
  have ha : 0 ≤ expected a b := sub_nonneg.mpr (by exact_mod_cast hw.sorted)
  have hb : expected a b ≤ (n:ℝ) := by
    rw [expected]
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast hw.ab.2.2)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg ha hm)]
  refine (add_le_add (direct hw d) (mul_le_mul hb hd hm (by positivity))).trans ?_
  exact le_of_eq (by ring)

lemma geometric (hl : 0 ≤ log n) (hc : 0 ≤ C) (hk : 0 ≤ K₀)
    (hu : |A₀| ≤ K₀ * apErr n) (hv : |A₀| ≤ (1+C)*((n:ℝ)/d)*log n) :
    |A₀| ≤ major (√(K₀ * (1+C))) n d := by
  have h := mul_le_mul hu hv (abs_nonneg _) (abs_nonneg _ |>.trans hu)
  have hm : 0 ≤ major (√(K₀ * (1+C))) n d := by unfold major; positivity
  refine le_of_sq_le_sq ?_ hm
  have hr : 0 ≤ ratio n d := by unfold ratio; positivity
  rw [sq]
  refine h.trans (le_of_eq ?_)
  rw [major, mul_pow, show (quarter (ratio n d)^2)^2 = ratio n d by
        rw [← pow_mul]; exact q_four hr]
  simp only [mul_pow, sq_sqrt (by positivity : 0 ≤ K₀*(1+C)),sq_sqrt hl,
    sq_sqrt (by positivity : 0 ≤ (n:ℝ)),ratio,apErr]
  ring

def Rows (n a b : ℕ) (C : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ a → ∀ j : ℕ, a ≤ j → j ≤ b →
    |billRow n a j d| ≤ major C n d

theorem rows (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b, Window n a b → Rows n a b C := by
  obtain ⟨K,hK,hr⟩ := Balance.rows g
  obtain ⟨D,hD,hd⟩ := cheap
  have hd' : 0 < D := by linarith
  refine ⟨√(K * (1+D)),by positivity,?_⟩
  filter_upwards [hd] with n h a b hw d h1 h2 j ha hb
  have hw' : Window n a j := ⟨hw.large,hw.high,hw.lower,ha,hb.trans hw.upper⟩
  exact geometric (by linarith [hw.high]) hd'.le hK.le (hr hw j ha hb d h1 h2)
    (sweep_bound hw' h h1 (h2.trans (hw.sorted.trans hw.ab.2.2)))

#print axioms sweep_bound
#print axioms geometric
#print axioms rows

end ZwsAudit.Quint
end
