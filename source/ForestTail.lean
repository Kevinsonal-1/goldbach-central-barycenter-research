import ForestMass
namespace Barycenter.Forest
open Finset Real Filter Shadow P2Rows Barycenter.Alignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {D : SetN} {t i j k r a b c d v : ℕ} {σ τ : Bits} {M : Mask}

def prepend (r : ℕ) (σ : Bits) : Bits
  | 0 => r
  | k+1 => σ k

lemma prepend_bin (hr : r≤1) (h : binary σ) : binary (prepend r σ) := by
  intro l
  cases l
  · exact hr
  · exact h _

lemma step_branch (i r : ℕ) (σ : Bits) (k : ℕ) :
    branch i (prepend r σ) (k+1) = branch (2*i+r) σ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [branch,ih,prepend,branch]

lemma step_scale (t k : ℕ) : scale t (k+1) = scale (2*t) k := by
  unfold scale
  rw [pow_succ,mul_assoc]

lemma safe_push (hv : i∉D t) (hc : clear D (2*t) (2*i+r) σ) :
    clear D t i (prepend r σ) := by
  intro k
  cases k with
  | zero => simpa only [branch,scale,pow_zero,one_mul] using hv
  | succ k => rw [step_branch,step_scale];exact hc k

lemma first_step (h : j∈reach D t i (k+1)) :
    i∉D t ∧ ∃ r : ℕ, r≤1 ∧ j∈reach D (2*t) (2*i+r) k := by
  rw [reach] at h
  split at h
  · simp at h
  next hi =>
    refine ⟨hi,?_⟩
    rcases mem_union.mp h with h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩

lemma end_free (h : j∈reach D t i k) : j∉D (scale t k) := by
  induction k generalizing t i with
  | zero =>
    rw [reach] at h
    split at h
    · simp at h
    next hi =>
      rw [scale,pow_zero,one_mul,mem_singleton.mp h]
      exact hi
  | succ k ih =>
    obtain ⟨_,r,_,hr⟩ := first_step h
    rw [step_scale]
    exact ih hr

lemma realize (ht : 1≤t) (hl : 4≤log t) (hi : i∈block t)
    (h : j∈reach (fence D b) t i k) (hb : binary τ)
    (hc : clear D (scale t k) j τ) :
    ∃ σ : Bits, binary σ ∧ branch i σ k = j ∧ (∀ l,σ (k+l)=τ l) ∧ clear D t i σ := by
  induction k generalizing t i with
  | zero =>
    rw [reach] at h
    split at h
    · simp at h
    next =>
      have he := mem_singleton.mp h
      subst j
      refine ⟨τ,hb,rfl,by simp,?_⟩
      simpa only [scale,pow_zero,one_mul] using hc
  | succ k ih =>
    obtain ⟨hf,r,hr,hr'⟩ := first_step h
    rw [step_scale] at hc
    have hl' : 4 ≤ log ↑(2*t:ℕ) := hl.trans <|
      log_le_log (by positivity) (by exact_mod_cast (show t≤2*t by omega))
    obtain ⟨σ,hs,he,htail,hclear⟩ := ih (by omega) hl' (next_row hi hr) hr' hc
    have hu : i∉D t := light_safe (light_start hi hf)
      (by rw [card_singleton,Nat.cast_one];exact one_le_pow₀ (by linarith)) (mem_singleton_self _)
    refine ⟨prepend r σ,prepend_bin hr hs,(step_branch ..).trans he,?_,safe_push hu hclear⟩
    intro l
    rw [Nat.succ_add,prepend,htail]

#print axioms end_free
#print axioms realize
end
end Barycenter.Forest
