import PrimeRetain
namespace Barycenter.Routes
open Finset Real Filter Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t n m p q i j k e b c d a v u y z : ℕ} {σ τ : Bits} {M : Mask}


lemma quiet_both (ht : 1≤t) (hl : 4≤log t) (hi : i ∈ block t)
    (hv : i∉layers c (blocked v) 1 t) (hj : (Nat.dist i j:ℝ) ≤ (log t)^c) :
    j∈block t ∧ j∉bad t ∧ 2*j∉RowsPrime.failed t v := by
  have hh (u : ℕ) (h : (Nat.dist i u:ℝ) ≤ (log t)^c) : u∉blocked v t := by
    have hx := jump_mem (v:=0) hl h (by rw [pow_zero];exact ht)
    rw [pow_zero,one_mul] at hx
    exact hop (d:=0) hv hx
  have hb := mem_Ico.mp hi
  have hs (u : ℕ) (he : u∈Shadow.edges t) : Nat.dist i j < Nat.dist i u :=
    lt_of_not_ge fun hm => hh u ((Nat.cast_le.mpr hm).trans hj)
      (mem_union_left _ (mem_union_right _ he))
  have h₀ := hs (4*t) (mem_insert_self _ _)
  have h₁ := hs (5*t) (mem_insert_of_mem (mem_singleton_self _))
  unfold Nat.dist at h₀ h₁
  exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
    fun h => hh j hj (mem_union_left _ (mem_union_left _ h)),
    fun h => hh j hj (mem_union_right _ (mem_image.mpr ⟨2*j,h,by omega⟩))⟩

def inZone (v c t i : ℕ) (σ : Bits) := ∀ k j : ℕ,
  (Nat.dist (branch i σ k) j:ℝ) ≤ (log (scale t k))^c →
    j∈block (scale t k) ∧ j∉bad (scale t k) ∧ 2*j∉RowsPrime.failed (scale t k) v

lemma zone_joint (ht : 1≤t) (hl : 4≤log t) (hi : i∈block t) (hs : binary σ)
    (hv : clear (layers c (blocked v) 1) t i σ) : inZone v c t i σ := by
  intro k j hj
  have h₀ : 4 ≤ log (scale t k) := by linarith [scale_log hl k, Nat.cast_nonneg (α:=ℝ) k]
  have h₁ := ht.trans (show t ≤ scale t k from Nat.le_mul_of_pos_left _ (by positivity))
  exact quiet_both h₁ h₀ (branch_block hi hs k) (hv k) hj

def fourTargets (v t i e : ℕ) := ∀ p : ℕ, Mid (2*i) p → ∀ j : ℕ, j ≤ 6 →
  let m := 2*(2*i)+2*e
  let y := 4*p+2*e+2*j-6
  (m%3=0 ∨ m%3=y%3) → ∀ d : ℕ, 0<d → (d:ℝ) ≤ (log t)^v →
    ∃ z : ℕ, (Nat.dist z y:ℝ)*(log t)^v ≤ t ∧ z ≡ y [MOD 6*d] ∧ retained t (2*i+e) z

def fieldReady (v t : ℕ) := ready t ∧ 4 ≤ log t ∧ 2≤t ∧
    ∀ i∈block t, 2*i∉RowsPrime.failed t v →
    ∀ e≤1, 2*i+e∉bad (2*t) → fourTargets v t i e

lemma field_event (v : ℕ) : ∀ᶠ t : ℕ in atTop, fieldReady v t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp prepared
  filter_upwards [RowsPrime.central_rows 1 v,log_event 80000000000,eventually_ge_atTop (N+2)]
    with t h hl ht
  refine ⟨hN t (by omega),by linarith,by omega,?_⟩
  intro i hi he e he' hb p hp j hj m y h₀ d hd hd'
  have hx := mem_Ico.mp hi
  have hu : 2*i+e ∈ block (2*t) := mem_Ico.mpr ⟨by omega,by omega⟩
  have ha := (hN (2*t) (by omega) _ hu hb).2.2.1
  obtain ⟨z,hz,hh,hk⟩ := h.2 (2*i) (by omega) (by omega) he p hp e j he' hj h₀ d hd hd'
  rw [show 2*(2*i)+2*e=2*(2*i+e) by omega] at hk
  exact ⟨z,hz,hh,keep (by omega) (by omega) hl ha hk⟩

#print axioms field_event
#print axioms zone_joint
end
end Barycenter.Routes
