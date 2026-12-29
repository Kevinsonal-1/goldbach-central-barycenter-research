-- A finite summation-by-parts estimate on the logarithmic scale.
import ParityHarmonic
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


open AnalyticNumberTheory.PrimeDistribution
variable {L B C x z : ℝ}

def slope (L x : ℝ) : ℝ := 1/(L-x)
def potential (L B C x : ℝ) : ℝ := log (L-x) - (B-L+C)*slope L x

lemma slope_mono (hx : x ≤ z) (hz : z < L) : slope L x ≤ slope L z :=
  one_div_le_one_div_of_le (sub_pos.mpr hz) (by linarith only [hx])

lemma potential_step (hx : x ≤ z) (hz : z < L) (B C : ℝ) :
    (slope L z - slope L x)*(B-z+C) ≤ potential L B C x - potential L B C z := by
  have h₀ := sub_pos.mpr (hx.trans_lt hz)
  have h₁ := sub_pos.mpr hz
  have hh := one_sub_inv_le_log_of_pos (div_pos h₀ h₁)
  rw [log_div h₀.ne' h₁.ne',inv_div] at hh
  have he : (slope L z-slope L x)*(L-z) = 1-(L-z)/(L-x) := by
    unfold slope
    field_simp
  unfold potential
  linarith only [hh,he]

def tailCost : ℝ := 1+2*mertensOneBound
lemma tailCost_pos : 0 < tailCost := by unfold tailCost; have := mertensOneBound_pos;positivity

def charge (p : ℕ) : ℝ := log p / p
def window (U : Finset ℕ) (x B : ℝ) : Prop := ∀ l∈U,l.Prime ∧ x ≤ log l ∧ log l ≤ B

lemma tail_bound {U : Finset ℕ} (h : window U x B) (hx : x ≤ B) :
    ∑ l∈U,charge l ≤ B-x+tailCost := by
  rcases U.eq_empty_or_nonempty with h₀|h₀
  · rw [h₀,sum_empty]
    linarith only [hx,tailCost_pos]
  let a := U.min' h₀
  let b := U.max' h₀
  have ha : a∈U := min'_mem _ _
  have hb : b∈U := max'_mem _ _
  obtain ⟨hp,ha',_⟩ := h a ha
  obtain ⟨hp',_,hb'⟩ := h b hb
  have hab : a ≤ b := le_max' _ _ ha
  have hsub : U ⊆ insert a (b.primesLE \ a.primesLE) := by
    intro l hl
    have h₁ : a ≤ l := min'_le _ _ hl
    have h₂ : l ≤ b := le_max' _ _ hl
    have hl' := (h l hl).1
    rcases eq_or_ne l a with e|e
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h₂,hl'⟩,
      fun hh => e (le_antisymm (Nat.mem_primesLE.mp hh).1 h₁)⟩))
  have he : a ∉ b.primesLE \ a.primesLE :=
    fun hh => (mem_sdiff.mp hh).2 (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩)
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=charge) hsub
    (fun _ _ _ => div_nonneg (log_natCast_nonneg _) (by positivity))
  rw [sum_insert he,sum_sdiff_eq_sub (Nat.primesLE_mono hab)] at h₂
  have h₃ := (abs_le.mp (abs_mertens_one_sub_log_le (by exact_mod_cast hp.one_le : (1:ℝ) ≤ a))).1
  have h₄ := (abs_le.mp (abs_mertens_one_sub_log_le (by exact_mod_cast hp'.one_le : (1:ℝ) ≤ b))).2
  rw [Nat.floor_natCast] at h₃ h₄
  have h₅ : charge a ≤ 1 := by
    have h₆ := hp.pos
    exact (div_le_one (by positivity : 0 < (a:ℝ))).mpr
      ((log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one))
  refine h₂.trans ?_
  unfold charge tailCost at *
  linarith only [h₃,h₄,h₅,ha',hb']

lemma abel_shift (U : Finset ℕ) (h : window U x B) (hx : x ≤ B) (hB : B < L) :
    ∑ l∈U, charge l * (slope L (log l) - slope L x) ≤
      potential L B tailCost x - potential L B tailCost B := by
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h₀|h₀
    · rw [h₀,sum_empty]
      exact (mul_nonneg (sub_nonneg.mpr (slope_mono hx hB))
        (by linarith only [tailCost_pos] : 0 ≤ B-B+tailCost)).trans (potential_step hx hB B tailCost)
    let a := U.min' h₀
    let z := log a
    have ha : a∈U := min'_mem _ _
    have haz : x ≤ z := (h a ha).2.1
    have hzb : z ≤ B := (h a ha).2.2
    have h' : window U z B := by
      intro l hl
      have hp := (h a ha).1.pos
      exact ⟨(h l hl).1,log_le_log (by positivity : 0 < (a:ℝ))
        (Nat.cast_le.mpr (min'_le _ _ hl)),(h l hl).2.2⟩
    have hr := ih (U.erase a) (erase_ssubset ha)
      (show window (U.erase a) z B from fun l hl => h' l (mem_erase.mp hl).2) hzb
    have hd := (mul_le_mul_of_nonneg_left (tail_bound h' hzb)
      (sub_nonneg.mpr (slope_mono haz (hzb.trans_lt hB)))).trans
        (potential_step haz (hzb.trans_lt hB) B tailCost)
    have he : (∑ l∈U,charge l*(slope L (log l)-slope L z)) =
        ∑ l∈U.erase a,charge l*(slope L (log l)-slope L z) := by
      rw [←add_sum_erase U (fun l => charge l*(slope L (log l)-slope L z)) ha]
      simp only [z,sub_self,mul_zero,zero_add]
    have hv := (add_le_add hd (he.trans_le hr)).trans_eq
      (sub_add_sub_cancel _ _ _)
    refine le_trans (le_of_eq ?_) hv
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

theorem abel_window (U : Finset ℕ) (h : window U x B) (hx : x ≤ B) (hB : B < L) :
    ∑ l∈U, charge l * slope L (log l) ≤
      log (L-x)-log (L-B) + tailCost/(L-B) := by
  have h₁ := sub_pos.mpr (hx.trans_lt hB)
  have h₂ := sub_pos.mpr hB
  have hv := abel_shift U h hx hB
  simp_rw [mul_sub] at hv
  rw [sum_sub_distrib,←sum_mul] at hv
  have hs := mul_le_mul_of_nonneg_right (tail_bound h hx)
    (show 0 ≤ slope L x by unfold slope; positivity)
  have he : potential L B tailCost x - potential L B tailCost B +
      (B-x+tailCost)*slope L x = log (L-x)-log (L-B) + tailCost/(L-B) := by
    unfold potential slope
    field_simp
    ring
  linarith only [hv,hs,he]

#print axioms tail_bound
#print axioms abel_window
end
end Barycenter.Parity
