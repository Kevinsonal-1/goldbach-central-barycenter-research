import BoostSupply
namespace Barycenter.RowEight.Boost
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open RowsPrime Rect Parity Nine
variable {r y j q : ℕ}
def StrongWitness (t n e j p : ℕ) : Prop :=
  let m := 2*n+2*e
  let y := goal e j p
  y < m ∧ (full m y).Nonempty ∧
    power m * (t:ℝ) ≤ 8000000000 * (full m y).card * (log t)^4 ∧
    power m * (t:ℝ) ≤ 4000000000 * (T t m y-S t m y) * (log t)^4

theorem parent_info : ∀ᶠ t : ℕ in atTop,
    ∀ n : ℕ, 8*t ≤ n → n < 10*t →
    ∀ r e j : ℕ, e ≤ 1 → j ≤ 6 → ∀ p∈parents t n r e j,
      p.Prime ∧ p ≡ r [MOD 3] ∧ Mid n p ∧ 2*p < n ∧
      Child n e p ∧ StrongWitness t n e j p := by
  filter_upwards [threshold_large,eventually_ge_atTop (16:ℕ)] with t hL ht n hn hu r e j he hj p hp
  obtain ⟨hv,hp⟩ := mem_filter.mp hp
  obtain ⟨_,_,hpr,hr⟩ := prime_range hv
  obtain ⟨hm,hlt⟩ := parent_geo ht hn hu hv
  obtain ⟨hy,hh⟩ := mem_filter.mp hp
  have hbox := (fiber_box ht hn hu he hj hy).2
  let m := 2*n+2*e
  let y := goal e j p
  have hc : power m * (t:ℝ) ≤ 4000000000*(log t)^4*count m y :=
    hh.trans (mul_le_mul_of_nonneg_left (fiber_hits ht hn hu he hj hy) (by positivity))
  have h₀ := hL m y ((le_mul_of_one_le_left (Nat.cast_nonneg _) (power_one _)).trans hc)
  have h₁ := four_bound hbox.ne h₀
  have h₂ : 4*t < m := by unfold m;omega
  have h₃ := full_gap (y:=y) h₂
  have hf : (full m y).Nonempty := by
    have hx : (work m y).card ≤ (full m y).card + 3 := work_to_full hbox.ne
    exact card_pos.mp (by omega)
  refine ⟨hpr,hr,hm,hlt,shifted_child hj hf,hbox,hf,?_,?_⟩
  · linarith only [hc,mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((log t)^2))]
  linarith only [hc,mul_le_mul_of_nonneg_right (h₁.trans h₃) (show 0 ≤ (log t)^4 by positivity)]



lemma witness_lower (h : StrongWitness t n e j p) :
    Nine.Witness t n e j p := by
  have h₀ := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) t) (power_one (2*n+2*e))
  exact ⟨h.1,h.2.1,h₀.trans h.2.2.1,h₀.trans h.2.2.2⟩

#print axioms parent_info
#print axioms witness_lower
end
end Barycenter.RowEight.Boost
