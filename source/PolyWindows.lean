import Quantitative

namespace Barycenter.Correlation
open Filter Barycenter.Uniform Barycenter.Spectrum Real

/-- One common sieve level on windows of length 4H starting between 4H+1 and
16X. The exponent B is allowed to depend on both window scale and accuracy.
The cut at position J is the one used by Spectrum.liftAt. -/
def PolyWindows : Prop :=
  ∀ A r : ℕ, 1 ≤ A → ∃ B : ℕ, ∀ᶠ X : ℕ in atTop, ∃ H z : ℕ, ∃ δ : ℝ,
    0 < H ∧ (H:ℝ)*(log X)^A ≤ X ∧ (X:ℝ) ≤ 2*H*(log X)^A ∧
    16 ≤ z ∧ (z:ℝ) ≤ (log X)^B ∧ gain z ≤ 2*log X ∧
    0 ≤ δ ∧ δ*(log X)^r ≤ 1 ∧
    ∀ J : ℕ, 5*H+1 ≤ J → J ≤ 16*X + H →
      small (liftAt theta J H - liftAt (rough z) J H) δ

end Barycenter.Correlation
