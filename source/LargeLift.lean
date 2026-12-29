import SingleCorrelation

namespace Barycenter.Correlation
open Finset Filter Barycenter.Uniform Barycenter.Spectrum Real
open scoped Classical ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
variable {A B L K δ η : ℝ}

variable {u v : ℂ}

variable {H J X b h a z k r i j q : ℕ} {w v₀ : ℕ → ℝ}

open Barycenter.Triple AnalyticNumberTheory.AdditiveNumberTheory
variable {Y y Z t m n W c : ℕ} {α β : ℝ}


/-- A single cyclic test function, padded by zeros after the indicated cutoff. -/
def liftSegment (w : ℕ → ℝ) (m : ℕ) (x : ZMod N) :=
  if x.val < m then w x.val else 0

lemma liftSegment_small (hN : N=16*H+1) (hm : m=4*H)
    (hf : Uniform.small (place w 0 H) δ) :
    Uniform.small (liftSegment (N:=N) w m) δ := by
  subst N m
  have e : liftSegment (N:=16*H+1) w (4*H) = place w 0 H := by
    funext x
    simp only [liftSegment,place,zero_add]
  rw [e]
  exact hf

omit [NeZero N] in
lemma liftSegment_at (hm : m ≤ N) (hn : n < m) :
    liftSegment (N:=N) w m (n:ZMod N) = w n := by
  rw [liftSegment,ZMod.val_natCast_of_lt (hn.trans_le hm),ite_eq_left hn]

def largeLift (t z : ℕ) : ZMod (128*t+1) → ℝ :=
  liftSegment (theta-rough z) (32*t)

theorem largeLift_at (ht : 0<t) (hn : n ≤ 16*t) :
    largeLift t z (n:ZMod (128*t+1)) = theta n-rough z n :=
  liftSegment_at (w:=theta-rough z) (by omega : 32*t≤128*t+1) (by omega)

theorem largeLift_level (hs : LevelWindows) (b U : ℕ) :
    ∃ D : ℕ, U ≤ D ∧ ∀ᶠ t : ℕ in atTop, ∀ z k : ℕ,
      Level (8192*t) z k D →
      Uniform.small (largeLift t z) (1/(log t)^b) := by
  obtain ⟨D,hD,hv⟩ := hs b U
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 hv
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop t₀,eventually_ge_atTop (2:ℕ)] with t h ht
  intro z k hk
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hp : log t ≤ log (512*t:ℕ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show t≤512*t by omega))
  have hj := h₀ (512*t) (by omega) z k
    (by rwa [show 16*(512*t) = 8192*t by omega]) 0 (by omega)
  rw [Nat.zero_sub] at hj
  have hw : 0 < log (512*t:ℕ) := hl.trans_le hp
  unfold largeLift
  refine liftSegment_small (H:=512*t/64) (by omega) (by omega) ?_
  exact relax_small (by positivity)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hl.le hp _)) hj

theorem largeLift_windows (hs : PolyWindows) (b U : ℕ) :
    ∃ D : ℕ, U ≤ D ∧ ∀ᶠ t : ℕ in atTop, ∀ z k : ℕ,
      Level (8192*t) z k D →
      Uniform.small (largeLift t z) (1/(log t)^b) :=
  largeLift_level (level_windows (prime_of_windows hs)) b U

#print axioms largeLift_at
#print axioms largeLift_level
#print axioms largeLift_windows
end
end Barycenter.Correlation

