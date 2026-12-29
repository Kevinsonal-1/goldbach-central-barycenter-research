import PrimeStep
namespace Barycenter.Routes
open Finset Real Filter Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t n m p q i j k e b c d a v u y z : ℕ} {σ τ : Bits} {M : Mask}


def select (v t i p e : ℕ) (mode : Bool) : ℕ :=
  if h : ∃ q, stepOK v t i p e mode q then Classical.choose h else 0

def run (v t i p : ℕ) (σ : Bits) (μ : ℕ → Bool) : ℕ → ℕ
  | 0 => p
  | k+1 => select v (scale t k) (branch i σ k) (run v t i p σ μ k) (σ k) (μ k)

lemma selected (ht : 1≤t) (hl : 4 ≤ log t) (h : twoModes v c t i σ)
    (k : ℕ) {x : ℕ} (hx : x∈labels (scale t k) (branch i σ k)) (mode : Bool) :
    stepOK v (scale t k) (branch i σ k) x (σ k) mode
      (select v (scale t k) (branch i σ k) x (σ k) mode) := by
  have hm := h.1.2.1 k
  have hh := h.2.2 k (branch i σ k) (by rw [Nat.dist_self,Nat.cast_zero];positivity)
    (σ k) hm.1 (by rw [branch,Nat.dist_self,Nat.cast_zero];positivity)
  have hi : t ≤ scale t k := Nat.le_mul_of_pos_left _ (by positivity)
  have hs := log_le_log (Nat.cast_pos.mpr ht) (Nat.cast_le.mpr hi : (t:ℝ) ≤ scale t k)
  have hv := can_step (ht.trans hi) (hl.trans hs) hx (hm.2.2.2.2.2 x hx) hh mode
  rw [select,dite_eq_left hv]
  exact Classical.choose_spec hv

variable {μ : ℕ → Bool}

lemma run_keeps (ht : 1≤t) (hl : 4 ≤ log t) (h : twoModes v c t i σ)
    (hp : p∈labels t i) (k : ℕ) :
    run v t i p σ μ k ∈ labels (scale t k) (branch i σ k) := by
  induction k with
  | zero => simpa only [run,branch,scale,pow_zero,one_mul] using hp
  | succ k ih =>
    rw [run,branch,scale_succ]
    exact (selected ht hl h k ih (μ k)).1

theorem switch_path (ht : 1≤t) (hl : 4 ≤ log t) (h : twoModes v c t i σ)
    (hp : p∈labels t i) (μ : ℕ → Bool) (k : ℕ) :
    let s := scale t k
    let n := 2*branch i σ k
    let m := 2*branch i σ (k+1)
    let x := run v t i p σ μ k
    let q := run v t i p σ μ (k+1)
    8*s ≤ n ∧ n < 10*s ∧ 262144 ≤ n ∧ Even n ∧
    m = 2*n+2*σ k ∧ σ k ≤ 1 ∧ Pair n x ∧ Mid n x ∧ Pair m q ∧ Mid m q ∧
      ∃ r : ℕ, r < m ∧ r.Prime ∧ q ≠ r ∧
        if μ k then
          (m-r).Prime ∧ (Nat.dist (q+r) (4*x+2*σ k):ℝ)*(log s)^v ≤ s+2*(log s)^v
        else Chen.Strict2 s (m-r) ∧ Nat.dist (q+r) (4*x+2*σ k) ≤ 2 := by
  dsimp only
  have ih := run_keeps (μ:=μ) ht hl h hp k
  have hk := h.1.2.1 k
  have hi := mem_Ico.mp hk.2.1
  obtain ⟨hx,hx'⟩ := parent_mem.mp ((mem_filter.mp ih).1)
  obtain ⟨_,hq₁,hq₂,hq₃⟩ := selected ht hl h k ih (μ k)
  have hm : 2*branch i σ (k+1) = 2*(2*branch i σ k)+2*σ k := by rw [branch];omega
  rw [hm,run]
  exact ⟨by omega,by omega,hk.2.2.1,even_two_mul _,rfl,hk.1,hx,hx',hq₁,hq₂,hq₃⟩

#print axioms run_keeps
#print axioms switch_path
end
end Barycenter.Routes
