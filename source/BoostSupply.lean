import BoostRows
import BoostPower
namespace Barycenter.RowEight.Boost
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open RowsPrime Rect LocalFourth Nine
variable {r y j q : ℕ}

def usable (t n r e j : ℕ) :=
  illuminated t (6*t) (2*n+2*e) (fibers t r e j)

def parents (t n r e j : ℕ) := (primes t r).filter fun p =>
    goal e j p∈usable t n r e j

lemma usable_card (t n r e j : ℕ) :
    (usable t n r e j).card ≤ (parents t n r e j).card := by
  have hs : usable t n r e j ⊆ (parents t n r e j).image (goal e j) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hy⟩,rfl⟩
  exact (card_le_card hs).trans card_image_le

lemma lots_of_hits (ht : 16 ≤ t) (hn : 8*t ≤ n) (hu : n < 10*t) (hn' : n∉failures t)
    (hr : r∈Icc 1 2) (he : e ≤ 1) (hj : j ≤ 6) (hc : Ready n r e j) :
    ((fibers t r e j).card:ℝ)*power (2*n+2*e)*t ≤
      2000000000*(log t)^4*∑ y∈fibers t r e j, hits t (6*t) (2*n+2*e) y := by
  by_contra! h
  exact not_short hn' hr he hj (mem_filter.mpr
    ⟨mem_range.mpr (by omega),
      fun _ hy => ⟨(fiber_box ht hn hu he hj hy).1,fiber_clean hc hy⟩,h⟩)

theorem many_parents : ∀ᶠ t : ℕ in atTop,
    ∀ n : ℕ, 8*t ≤ n → n < 10*t → n∉failures t →
    ∀ r∈Icc 1 2, ∀ e j : ℕ, e ≤ 1 → j ≤ 6 → Ready n r e j →
      (t:ℝ) ≤ cost * (parents t n r e j).card * log t := by
  filter_upwards [nine_energy,primes_many,eventually_ge_atTop (16:ℕ)]
    with t hE hP ht n hn hu hn' r hr e j he hj hc
  have h₀ : (t:ℝ) ≤ 16*(fibers t r e j).card*log t := by
    rw [fibers_card]
    exact hP _ (pattern_coprime hr)
  have h₁ := lots_of_hits ht hn hu hn' hr he hj hc
  have h₃ := hE (2*n+2*e) (by omega) (by omega) (offset e j) (fibers t r e j)
    (fun _ hy => (fiber_geo ht he hj hy).2.2)
  have h := power_rule (by omega) h₀ h₁ (fun _ hy => fiber_hits ht hn hu he hj hy) h₃
  refine (cancel_power h).trans (mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (usable_card ..))
    cost_pos.le



lemma parent_weak (hp : p∈parents t n r e j) : p∈Nine.parents t n r e j := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hc,hd⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨ha,mem_filter.mpr ⟨hc,
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (power_one _)).trans hd⟩⟩

#print axioms lots_of_hits
#print axioms many_parents
#print axioms parent_weak
end
end Barycenter.RowEight.Boost
