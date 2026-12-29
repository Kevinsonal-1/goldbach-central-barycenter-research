import MaskPower
import MaskReject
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

open RowsPrime RowEight
open RowEight.Boost (illuminated power power_one)

def useful (Q : ℕ → Prop) (t n r e : ℕ) :=
  illuminated t (11*t) (2*n+2*e) (incoming Q t n r e (lane (n%3) r))

def choices (Q : ℕ → Prop) (t n r e : ℕ) :=
  (block Q t n r).filter fun p => goal e (lane (n%3) r) p∈useful Q t n r e

lemma useful_card (Q : ℕ → Prop) (t n r e : ℕ) :
    (useful Q t n r e).card ≤ (choices Q t n r e).card := by
  have hs : useful Q t n r e ⊆ (choices Q t n r e).image (goal e (lane (n%3) r)) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hy⟩,rfl⟩
  exact (card_le_card hs).trans card_image_le

lemma incoming_hit (ht : 32 ≤ t) (hn : strip t n) (he : e ≤ 1)
    (hy : y∈incoming Q t n r e (lane (n%3) r)) :
    hits t (11*t) (2*n+2*e) y ≤ count (2*n+2*e) y := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨hb,_,_,_,_,_,_,_,_,hh⟩ := block_info ht hn hp he
  unfold hits count
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := seats_ok hb hq
  exact in_work.mpr ⟨in_labels.mpr ⟨h₁,h₃⟩,by omega,
    in_labels.mpr ⟨h₂,hh _ (mem_filter.mp hq).1⟩⟩

lemma incoming_position (ht : 32 ≤ t) (hy : y∈incoming Q t n r e j) :
    Nine.Positioned t (Nine.offset e j) y := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨h,hpr,_⟩ := mem_filter.mp (mem_filter.mp hp).1
  have := (mem_Icc.mp h).1
  exact ⟨p,by omega,hpr,by unfold Nine.offset goal;omega⟩

lemma enough_hits (ht : 32 ≤ t) (hn : strip t n) (he : e ≤ 1) (hr : r∈range 3)
    (hn' : n∉obstacles Q t)
    (h₀ : (t:ℝ) ≤ 64 * (block Q t n r).card * (log t)^2) :
    let m := 2*n+2*e
    let Y := incoming Q t n r e (lane (n%3) r)
    (Y.card:ℝ)*power m*t ≤ 2000000000*(log t)^4*∑ y∈Y,hits t (11*t) m y := by
  dsimp only
  rw [incoming_card (by omega : 16 ≤ t)]
  by_contra! h
  apply hn'
  refine mem_union_right _ (mem_biUnion.mpr ⟨(n%3,r,e),?_,?_⟩)
  · exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
      mem_product.mpr ⟨hr,mem_range.mpr (by dsimp;omega)⟩⟩
  · have := hn.1
    have := hn.2.1
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hn,rfl,h₀,h⟩

theorem many_choices : ∀ᶠ t : ℕ in atTop, ∀ Q : ℕ → Prop, ∀ n : ℕ,
    strip t n → n∉obstacles Q t → ∀ r∈range 3,
    (t:ℝ) ≤ 64 * (block Q t n r).card * (log t)^2 →
    ∀ e : ℕ, e ≤ 1 → (t:ℝ) ≤ cost * (choices Q t n r e).card * (log t)^3 := by
  filter_upwards [Nine.nine_energy,eventually_ge_atTop (32:ℕ)] with t hE ht Q n hn hn' r hr h₀ e he
  let j := lane (n%3) r
  let Y := incoming Q t n r e j
  have h₁ : (t:ℝ) ≤ 64*Y.card*(log t)^2 := by
    unfold Y
    rwa [incoming_card (by omega : 16 ≤ t)]
  have h₂ := enough_hits ht hn he hr hn' h₀
  have := hn.1
  have := hn.2.1
  have h₃ := hE (2*n+2*e) (by omega) (by omega) (Nine.offset e j) Y
    (fun _ hy => incoming_position ht hy)
  have h := power_rule (by omega) h₁ h₂ (fun _ hy => incoming_hit ht hn he hy) h₃
  refine (cancel_power h).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (log_natCast_nonneg _) _))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (useful_card ..)) cost_pos.le

#print axioms incoming_hit
#print axioms enough_hits
#print axioms many_choices
end
end Barycenter.ShiftMatrix
