import TenPower
import TenSupply
import MaskWitness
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

open RowEight (inflation)
open RowsPrime

lemma parent_eq (ht : 32 ≤ t) (hn : strip t n) (he : e ≤ 1) :
    RowEight.Ten.parent (2*n+2*e) = n := by
  obtain ⟨ha,_,w,hw⟩ := hn
  unfold RowEight.Ten.parent
  omega

lemma dual_position (ht : 32 ≤ t) (hn : strip t n) (he : e ≤ 1)
    (hy : y∈incoming Nat.Prime t n r e j) :
    RowEight.Ten.DualPosition t (2*n+2*e) (RowEight.Nine.offset e j) y := by
  refine ⟨incoming_position ht hy,?_⟩
  rw [parent_eq ht hn he]
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,_,hh⟩ := mem_filter.mp hp
  have := mem_Icc.mp (mem_filter.mp ha).1
  have := hn.1
  exact ⟨n-p,by omega,hh,by unfold goal RowEight.Nine.offset;omega⟩

theorem ten_choices : ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, strip t n → n∉extraRows t →
    ∃ r∈range 3, ∀ e : ℕ, e ≤ 1 →
      inflation n * t ≤ Ten.cost * (choices Nat.Prime t n r e).card * (log t)^2 := by
  filter_upwards [RowEight.Ten.ten_energy,eventually_ge_atTop (32:ℕ)] with t hE ht n hn hn'
  obtain ⟨r,hr,h₀,h₀'⟩ := weighted_block ht hn hn'
  refine ⟨r,hr,?_⟩
  intro e he
  let j := lane (n%3) r
  let Y := incoming Nat.Prime t n r e j
  have h₁ : inflation n * t ≤ 64*inflation 2*Y.card*(log t)^2 := by
    unfold Y
    rwa [incoming_card (by omega : 16 ≤ t)]
  have h₂ := enough_hits ht hn he hr
    (fun hh => hn' (mem_union_right _ hh)) h₀
  have := hn.1
  have := hn.2.1
  have h₃ := hE (2*n+2*e) (by omega) (by omega) (RowEight.Nine.offset e j) Y
    (fun _ hy => dual_position ht hn he hy)
  rw [parent_eq ht hn he] at h₃
  have h := Ten.power_rule (by omega) h₁ h₂ (fun _ hy => incoming_hit ht hn he hy) h₃
  refine (Ten.cancel_power h).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (useful_card ..)) Ten.cost_pos.le

theorem ten_of_rectangles (A : ℕ) : ∀ᶠ t : ℕ in atTop, Rectangles Nat.Prime t (A+4) →
    ((extraRows t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉extraRows t →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
        ∃ D : Finset ℕ, inflation n * t ≤ Ten.cost * D.card * (log t)^2 ∧
        ∀ p∈D, Pair n p ∧ Mid n p ∧ n<2*p ∧
          Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  filter_upwards [extra_bound A,ten_choices,choice_info] with t h hc hi hr
  refine ⟨h hr,?_⟩
  intro n h₁ h₂ he hn
  have hs : strip t n := ⟨h₁,h₂,he⟩
  obtain ⟨r,_,hw⟩ := hc n hs hn
  have hj := lane_bounds (n%3) r
  refine ⟨_,hj.1,hj.2,?_⟩
  intro e he'
  refine ⟨_,hw e he',?_⟩
  intro p hp
  obtain ⟨h₅,h₆,h₇,hh⟩ := hi Nat.Prime n hs r e he' p hp
  exact ⟨⟨h₅,h₆,h₇⟩,hh⟩

#print axioms Ten.cost_pos
#print axioms dual_position
#print axioms ten_choices
#print axioms ten_of_rectangles
end
end Barycenter.ShiftMatrix
