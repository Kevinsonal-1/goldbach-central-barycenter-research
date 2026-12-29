import BoostWitness
namespace Barycenter.RowEight.Boost
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Nine
theorem prime_classes (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((failures t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 8*t ≤ n → n < 10*t → n∉failures t →
    ∀ r∈Icc 1 2, ∀ e j : ℕ, e ≤ 1 → j ≤ 6 → Ready n r e j →
      ∃ D : Finset ℕ, (t:ℝ) ≤ cost * D.card * log t ∧
      ∀ p∈D, p.Prime ∧ p ≡ r [MOD 3] ∧ Mid n p ∧ 2*p < n ∧
        Child n e p ∧ StrongWitness t n e j p := by
  filter_upwards [failures_bound A,many_parents,parent_info] with t hf hm hi
  exact ⟨hf,fun n hn hu hn' r hr e j he hj hc =>
    ⟨parents t n r e j,hm n hn hu hn' r hr e j he hj hc,hi n hn hu r e j he hj⟩⟩

/-- Typical even rows admit many central prime positions. Their complements
    are coprime to 6. The position sets may differ between the two branches. -/
theorem prime_rows (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((failures t).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 8*t ≤ n → n < 10*t → n∉failures t → Even n →
    ∀ e : ℕ, e ≤ 1 →
      ∃ D : Finset ℕ, (t:ℝ) ≤ cost * D.card * log t ∧
      ∀ p∈D, p.Prime ∧ (n-p).Coprime 6 ∧ Mid n p ∧ 2*p < n ∧
        Child n e p ∧ StrongWitness t n e (shift3 n) p := by
  filter_upwards [failures_bound A,many_parents,parent_info,eventually_ge_atTop (16:ℕ)]
    with t hf hm hi ht
  refine ⟨hf,?_⟩
  intro n hn hu hn' hev e he
  obtain ⟨hr,_,hj,hc⟩ := selected n e
  refine ⟨parents t n (residue3 n) e (shift3 n),hm n hn hu hn' _ hr e _ he hj hc,?_⟩
  intro p hp
  obtain ⟨hpr,_,hh⟩ := hi n hn hu _ _ _ he hj p hp
  exact ⟨hpr,parent_unit ht hn hev (mem_filter.mp hp).1,hh⟩


#print axioms density_gain
#print axioms rect_power
#print axioms cost_pos
#print axioms power_floor
#print axioms prime_classes
#print axioms prime_rows
end
end Barycenter.RowEight.Boost
