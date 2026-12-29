import RowWindow
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {X : ℕ}

def missing (X e : ℕ) := (Icc X (2*X)).filter fun n => 2*n+2*e∈defects (3*X)
def miss (X : ℕ) := missing X 0 ∪ missing X 1

lemma missing_card (X e : ℕ) :
    (missing X e).card ≤ (defects (3*X)).card := by
  refine card_le_card_of_injOn (fun n => 2*n+2*e) (fun _ h => (mem_filter.mp h).2) ?_
  intro n _ n' _ h
  dsimp at h
  omega

lemma miss_card (X : ℕ) : (miss X).card ≤ 2 * (defects (3*X)).card := by
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (missing_card X 0) (missing_card X 1)

theorem miss_bound (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((miss X).card:ℝ)*(log X)^A ≤ X := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (defects_bound (A+1))
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (N+2),hu.eventually_ge_atTop 6] with X hx hl
  have hx' : 0 < X := by omega
  change 6 ≤ log X at hl
  have hlog := log_le_log (by positivity : 0<(X:ℝ))
    (by exact_mod_cast (show X ≤ 3*X by omega) : (X:ℝ) ≤ (3*X:ℕ))
  have hb : ((miss X).card:ℝ) ≤ 2 * ((defects (3*X)).card:ℝ) := by
    exact_mod_cast miss_card X
  have hs := hN (3*X) (by omega)
  rw [pow_succ,←mul_assoc] at hs
  have hh := mul_le_mul hb (pow_le_pow_left₀ (log_natCast_nonneg X) hlog A)
      (pow_nonneg (log_natCast_nonneg X) _) (by positivity)
  refine hh.trans ?_
  have hv := mul_le_mul_of_nonneg_left (hl.trans hlog)
    (show 0 ≤ ((defects (3*X)).card:ℝ) * (log (3*X:ℕ))^A from
      mul_nonneg (by positivity) (pow_nonneg (log_natCast_nonneg _) _))
  push_cast at hs hv ⊢
  linarith only [hs,hv]

theorem rich_both (hx : 256 ≤ X) (hn : n∈Icc X (2*X))
    (hn' : n∉miss X) (he : e ≤ 1) : Rich (2*n+2*e) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have h₀ : 2*n+2*e∉defects (3*X) := by
    intro h
    apply hn'
    have hh : n∈missing X e := mem_filter.mpr ⟨hn,h⟩
    rcases (by omega : e=0 ∨ e=1) with rfl|rfl
    · exact mem_union_left _ hh
    exact mem_union_right _ hh
  exact outside_defects (by omega) (by omega) (by omega) ⟨n+e,by omega⟩ h₀

#print axioms miss_bound
#print axioms rich_both
end
end Barycenter.RowEight
