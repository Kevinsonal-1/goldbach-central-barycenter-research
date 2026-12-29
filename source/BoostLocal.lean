import BoostDensity
namespace Barycenter.RowEight.Boost
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Sifting Triple LocalFourth Weigh
variable {y u D : ℕ} {P : SetN}

-- Propagate the exact local factors through LocalFourth.cell_lower and true_lower.
theorem boosted_cell (hc : Clean m y) (hz : 16 ≤ z) (ht : t ≤ u) (ht' : u ≤ 12*t)
    (hsize : z^88 ≤ t) (hp : P ⊆ z.primesLE) :
    boost z m*(t:ℝ)/(7200*(log z)^4) ≤ (cell u t m y z).val P ∅ := by
  have hok := holes_ok hc P (show pure z.primesLE from fun _ h => (Nat.mem_primesLE.mp h).2)
  rw [cell_card,cell_empty hp]
  have hi := (interval_estimate (z:=z) 0 (by omega) (by decide : 0<1) ht ht'
    (by simpa using hsize) hok (fun _ h => (Nat.mem_primesLE.mp h).1)
    (by simp) (holes_bound m y P)).1
  rw [Nat.cast_one,div_one] at hi
  refine le_trans ?_ hi
  rw [show boost z m*(t:ℝ)/(7200*(log z)^4)=3/4*t*(boost z m/(5400*(log z)^4)) by ring]
  exact mul_le_mul_of_nonneg_left (density_gain hc hz P) (by positivity)


theorem boosted_true (h : box t u m y) (hc : Clean m y) (hz : 16 ≤ z)
    (hs : D*z^89 ≤ t) (hp : P ⊆ z.primesLE) {w : ℕ} (hw : 2 ≤ w)
    (hp' : P ⊆ w.primesLE) (hd : w^130 ≤ D) :
    boost z m*(t:ℝ)/(9600*(log z)^4) ≤ (trueMass u t m y z).val P ∅ + sectionBudget t u z D m y := by
  have hh := h
  unfold Triple.box at hh
  have hu : t ≤ u := by omega
  have hu' : u ≤ 12*t := by omega
  have h₀ : pure P := fun i hi => (Nat.mem_primesLE.mp (hp hi)).2
  have hd' : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hs' : z^88 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 88 ≤ 89)).trans
    ((Nat.le_mul_of_pos_left _ hd').trans hs)
  have he := lower (trueMass u t m y z) _ (cell_good hc (by omega) hu hu' hs hp)
    w hw h₀ (fun i hi => (Nat.mem_primesLE.mp (hp' hi)).1) hd
  refine le_trans ?_ (he.trans (add_le_add_right (budget_bound h h₀) _))
  rw [show boost z m*(t:ℝ)/(9600*(log z)^4) = 3/4*(boost z m*(t:ℝ)/(7200*(log z)^4)) by ring]
  exact mul_le_mul_of_nonneg_left (boosted_cell hc hz hu hu' hs' hp) (by norm_num)


#print axioms boosted_true
end
end Barycenter.RowEight.Boost
