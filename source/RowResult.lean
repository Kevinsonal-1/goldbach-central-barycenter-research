import RowTarget
import RowExceptions
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {X : ℕ}

def bill (k : ℕ) : ℝ := toll * ((4*k:ℕ):ℝ)^2
lemma bill_pos (hk : 0 < k) : 0 < bill k := mul_pos toll_pos (by positivity)

theorem rich_tags : ∀ᶠ n : ℕ in atTop, Even n → ∀ e : ℕ, e ≤ 1 →
    Rich (2*n+2*e) → ∀ k : ℕ, 0 < k → 4*k ≤ 2*n+2*e →
      ((2*n+2*e:ℕ):ℝ) ≤ bill k * ((tags n e k).card + 1:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp winners_many
  filter_upwards [eventually_ge_atTop (N+1)] with n hn hev e he hr k hk hkm
  obtain ⟨ha,hb⟩ := hN (2*n+2*e) (by omega) hr (4*k) (by omega) hkm
  have hs := tags_card (by omega) hev he hb
  exact ha.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr hs) 1) (bill_pos hk).le)

theorem varying_modulus (A : ℕ) : ∀ᶠ X : ℕ in atTop,
    ((miss X).card:ℝ)*(log X)^A ≤ X ∧
    ∀ n∈Icc X (2*X), n∉miss X → Even n → ∀ e : ℕ, e ≤ 1 →
      ∀ k : ℕ, 0 < k → 4*k ≤ 2*n+2*e →
        ((2*n+2*e:ℕ):ℝ) ≤ bill k * ((tags n e k).card + 1:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp rich_tags
  filter_upwards [miss_bound A,eventually_ge_atTop (N+256)] with X hm hx
  refine ⟨hm,?_⟩
  intro n hn hn' hev e he
  have := (mem_Icc.mp hn).1
  exact hN n (by omega) hev e he (rich_both (by omega) hn hn' he)

theorem fixed_modulus (A : ℕ) (hk : 0 < k) : ∀ᶠ X : ℕ in atTop,
    ((miss X).card:ℝ)*(log X)^A ≤ X ∧
    ∀ n∈Icc X (2*X), n∉miss X → Even n → ∀ e : ℕ, e ≤ 1 →
      (n:ℝ) ≤ bill k * (tags n e k).card := by
  filter_upwards [varying_modulus A, eventually_ge_atTop (4*k),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (bill k)] with X hx hl hh
  refine ⟨hx.1,?_⟩
  intro n hn hn' hev e he
  have hu := (mem_Icc.mp hn).1
  have hb : bill k ≤ (n:ℝ) := le_trans (show bill k ≤ (X:ℝ) from hh) (Nat.cast_le.mpr hu)
  have hs := hx.2 n hn hn' hev e he k hk (by omega)
  push_cast at hs
  linarith only [hb,hs,Nat.cast_nonneg (α:=ℝ) e]

#print axioms bill_pos
#print axioms rich_tags
#print axioms varying_modulus
#print axioms fixed_modulus
end
end Barycenter.RowEight
