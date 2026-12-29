import TenRows
import TenRefined
namespace Barycenter.ShiftMatrix
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open RowEight (inflation inflation_pos)
open AnalyticNumberTheory.AdditiveNumberTheory

lemma primary_lower (ht : 32 ≤ t) (hn : strip t n) : 1 ≤ primary n :=
  one_le_goldbachBinarySingularSeries_of_even hn.2.2 (by have := hn.1;omega)

lemma singular_block (ht : 32 ≤ t) (hn : strip t n)
    (h : n∉extraRows t) :
    ∃ r∈range 3, (t:ℝ) ≤ 64 * (block Nat.Prime t n r).card * (log t)^2 ∧
      primary n * t ≤ 64 * (block Nat.Prime t n r).card * (log t)^2 := by
  have hf : n∉RowEight.Ten.scarce (6*t) := fun hh => h (mem_union_left _ hh)
  obtain ⟨r,hr,hc⟩ := max_block (Q:=Nat.Prime) (fun _ hp => hp) hn
  have hx : primary n * t ≤ 64 * (block Nat.Prime t n r).card * (log t)^2 := by
    refine (weighted_heads ht hn hf).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast (show 16*(Diagonal.heads (6*t) n).card ≤ 64*(block Nat.Prime t n r).card by omega)
  exact ⟨r,hr,(le_mul_of_one_le_left (Nat.cast_nonneg _) (primary_lower ht hn)).trans hx,hx⟩

lemma inflate_ten {X : ℝ} (ht : 32 ≤ t) (hn : strip t n)
    (h : X ≤ RowEight.Ten.major * (inflation m)^4 * inflation n * (t:ℝ)^3) :
    X ≤ (RowEight.Ten.major * inflation 2) * (inflation m)^4 * primary n * (t:ℝ)^3 := by
  have hs : inflation n ≤ inflation 2 * primary n :=
    RowEight.Ten.series_strength (by have := hn.1;omega) hn.2.2
  have hp := RowEight.Ten.major_pos
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ RowEight.Ten.major * (inflation m)^4 * (t:ℝ)^3)]

theorem singular_choices : ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, strip t n → n∉extraRows t →
    ∃ r∈range 3, ∀ e : ℕ, e ≤ 1 →
      primary n * t ≤ Singular.cost * (choices Nat.Prime t n r e).card * (log t)^2 := by
  filter_upwards [RowEight.Ten.ten_energy,eventually_ge_atTop (32:ℕ)] with t hE ht n hn hn'
  obtain ⟨r,hr,h₀,h₀'⟩ := singular_block ht hn hn'
  refine ⟨r,hr,?_⟩
  intro e he
  let j := lane (n%3) r
  let Y := incoming Nat.Prime t n r e j
  have h₁ : primary n * t ≤ 64*Y.card*(log t)^2 := by
    unfold Y
    rwa [incoming_card (by omega : 16 ≤ t)]
  have h₂ := enough_hits ht hn he hr
    (fun hh => hn' (mem_union_right _ hh)) h₀
  have := hn.1
  have := hn.2.1
  have h₃ := hE (2*n+2*e) (by omega) (by omega) (RowEight.Nine.offset e j) Y
    (fun _ hy => dual_position ht hn he hy)
  rw [parent_eq ht hn he] at h₃
  have hp := primary_lower ht hn
  have h := Singular.power_rule (by omega) (zero_lt_one.trans_le hp) h₁ h₂
    (fun _ hy => incoming_hit ht hn he hy) (inflate_ten ht hn h₃)
  refine (Singular.cancel_power h).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (useful_card ..)) Singular.cost_pos.le


lemma singular_power {D : Finset ℕ} (ht : 32 ≤ t) (hn : strip t n)
    (h : primary n * t ≤ Singular.cost * D.card * (log t)^2) :
    inflation n * t ≤ Ten.cost * D.card * (log t)^2 := by
  have hs : inflation n ≤ inflation 2 * primary n :=
    RowEight.Ten.series_strength (by have := hn.1;omega) hn.2.2
  have he : Ten.cost = inflation 2 * Singular.cost := by
    unfold Ten.cost Singular.cost Ten.factor Singular.factor
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h (inflation_pos 2).le,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) t)]

lemma retained {D : Finset ℕ} (ht : 32 ≤ t) (hn : strip t n) (ho : n∉overfull (7*t))
    (h : primary n * t ≤ Singular.cost * D.card * (log t)^2) :
    ((RowEight.labels n).card:ℝ) ≤ 14 * Singular.cost * D.card := by
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  linarith only [whole_row ht hn ho,h]

#print axioms singular_block
#print axioms singular_choices
#print axioms singular_power
#print axioms retained
end
end Barycenter.ShiftMatrix
