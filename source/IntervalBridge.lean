import EveryLevel
import WindowCorrelation
import ExactFlowRoots
namespace Barycenter.FiberGap
open Finset Real Filter Spectrum BaryAverage Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096
variable {X n p e j t m q r A : ℕ}

open Transfer Correlation

def simultaneous (X n p : ℕ) :=
  ∀ e j : ℕ, e≤1 → j≤6 → legal p (n-p) e j →
    ∀ t : ℕ, t≤(X/2)^12 → gap X n p e j t

/-- Conditional on the stated interval estimate. Same row and parent exceptions
for both e, all admissible shifts and all indicated roughness thresholds. -/
theorem rows (u : DyadicUniformity) (a b : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ V ⊆ parents n, (V.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ V → simultaneous X n p ∧
            abundant X n p 0 0 ∧ abundant X n p 1 2 ∧
            (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) := by
  obtain ⟨D,hD,hd⟩ := quantitative_rows u a b
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_ge_atTop (128:ℕ)] with X h hx
  obtain ⟨E,hE,hw⟩ := h
  refine ⟨E,hE,?_⟩
  intro n hn he hu
  obtain ⟨h₀,V,hv,h₁,h₂⟩ := hw n hn he hu
  refine ⟨h₀,V,hv,h₁,?_⟩
  intro p hp h
  obtain ⟨ha,hb⟩ := h₂ p hp h
  exact ⟨fun _ _ h₃ h₄ hl _ ht => every_level hx (mem_Icc.mp hn).1 hp ha h₃ h₄ hl ht,hb⟩

theorem consequences (u : IntervalEstimate) :
    DyadicUniformity ∧ PolyWindows ∧ FourthCancellation ∧ PeakCancellation ∧
    PrimeCancellation ∧ PlainCancellation ∧
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) := by
  have ld := dyadic_from_interval u
  have lp := poly_from_interval u
  exact ⟨ld,lp,fourth_of_windows lp,peak_of_windows lp,prime_of_windows lp,
    fourth_iff_plain.mp (fourth_of_windows lp),one_third ld⟩

theorem near (u : IntervalEstimate) (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈Shadow.block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧
        ExactFlow.richRoot b (n/8) i :=
  ExactFlow.near_even (dyadic_from_interval u) a b

#print axioms rows
#print axioms consequences
#print axioms near
end
end Barycenter.FiberGap
