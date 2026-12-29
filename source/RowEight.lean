import RowResult
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Parity

/-- For almost every even n, each e separately has a positive fraction
    of central integer labels in any fixed prescribed central class.
    The label pair p, n-p is not required to be prime. -/
theorem central_rows (A : ℕ) (hk : 0 < k) : ∀ᶠ X : ℕ in atTop,
    ((miss X).card:ℝ)*(log X)^A ≤ X ∧
    ∀ n∈Icc X (2*X), n∉miss X → Even n → ∀ e : ℕ, e ≤ 1 →
      ∃ D : Finset ℕ, (n:ℝ) ≤ bill k * D.card ∧
        ∀ p∈D, Mid n p ∧ p ≡ n/2 [MOD k] ∧ p ≠ n/2 ∧ Child n e p ∧
          let m := 2*n+2*e
          let y := 4*p+2*e
          y ≠ m ∧ (full m y).Nonempty ∧
          (inflation m)^2 * (m:ℝ) ≤ 49152 * (full m y).card * (log m)^4 ∧
          ∀ t : ℕ, 4*t < m → S t m y < T t m y ∧
            (inflation m)^2 * (m:ℝ) ≤ 24576 * (T t m y-S t m y) * (log m)^4 := by
  filter_upwards [fixed_modulus A hk] with X hx
  refine ⟨hx.1,?_⟩
  intro n hn hn' hev e he
  refine ⟨tags n e k,hx.2 n hn hn' hev e he,?_⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := tag_info hev hp
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,fun _ ht => tag_gap hp ht⟩

#print axioms series_floor
#print axioms energy_bound
#print axioms mass_joint
#print axioms varying_modulus
#print axioms central_rows
end
end Barycenter.RowEight
