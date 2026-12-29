import NineSupply
import RowPort
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open RowsPrime Rect Parity
variable {r y j q : ℕ}

lemma threshold_large : ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ,
    (t:ℝ) ≤ 4000000000*(log t)^4*count m y → 8 ≤ (work m y).card := by
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Twin.slow 5,hu.eventually_ge_atTop 32000000000]
    with t hs ht m y hc
  change 32000000000 ≤ log t at ht
  have hv : 0 < log t := by linarith
  have he := hs.trans hc
  rw [pow_succ',mul_right_comm (4000000000:ℝ)] at he
  have hh := le_of_mul_le_mul_right he (by positivity)
  unfold count at hh
  have hx : (8:ℝ) ≤ (work m y).card := by linarith only [ht,hh]
  exact_mod_cast hx

lemma shifted_child (hj : j ≤ 6)
    (h : (full (2*n+2*e) (goal e j p)).Nonempty) : Child n e p := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨r,h₁,h₂,h₃,_,hy,_,hne,_⟩ := full_mem.mp hq
  exact ⟨q,r,h₁,h₃,hne,h₂,by rw [hy];unfold goal Nat.dist;omega⟩

def Witness (t n e j p : ℕ) : Prop :=
  let m := 2*n+2*e
  let y := goal e j p
  y < m ∧ (full m y).Nonempty ∧
    (t:ℝ) ≤ 8000000000 * (full m y).card * (log t)^4 ∧
    (t:ℝ) ≤ 4000000000 * (T t m y-S t m y) * (log t)^4

theorem parent_info : ∀ᶠ t : ℕ in atTop,
    ∀ n : ℕ, 8*t ≤ n → n < 10*t →
    ∀ r e j : ℕ, e ≤ 1 → j ≤ 6 → ∀ p∈parents t n r e j,
      p.Prime ∧ p ≡ r [MOD 3] ∧ Mid n p ∧ 2*p < n ∧
      Child n e p ∧ Witness t n e j p := by
  filter_upwards [threshold_large,eventually_ge_atTop (16:ℕ)] with t hL ht n hn hu r e j he hj p hp
  obtain ⟨hv,hp⟩ := mem_filter.mp hp
  obtain ⟨_,_,hpr,hr⟩ := prime_range hv
  obtain ⟨hm,hlt⟩ := parent_geo ht hn hu hv
  obtain ⟨hy,hh⟩ := mem_filter.mp hp
  have hbox := (fiber_box ht hn hu he hj hy).2
  let m := 2*n+2*e
  let y := goal e j p
  have hc : (t:ℝ) ≤ 4000000000*(log t)^4*count m y :=
    hh.trans (mul_le_mul_of_nonneg_left (fiber_hits ht hn hu he hj hy) (by positivity))
  have h₀ := hL m y hc
  have h₁ := four_bound hbox.ne h₀
  have h₂ : 4*t < m := by unfold m;omega
  have h₃ := full_gap (y:=y) h₂
  have hf : (full m y).Nonempty := by
    have hx : (work m y).card ≤ (full m y).card + 3 := work_to_full hbox.ne
    exact card_pos.mp (by omega)
  refine ⟨hpr,hr,hm,hlt,shifted_child hj hf,hbox,hf,?_,?_⟩
  · linarith only [hc,mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((log t)^2))]
  linarith only [hc,mul_le_mul_of_nonneg_right (h₁.trans h₃) (show 0 ≤ (log t)^4 by positivity)]

#print axioms shifted_child
#print axioms parent_info
end
end Barycenter.RowEight.Nine
