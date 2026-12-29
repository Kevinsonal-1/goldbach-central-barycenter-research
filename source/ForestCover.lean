import ForestTail
namespace Barycenter.Forest
open Finset Real Filter Shadow P2Rows Barycenter.Alignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {D : SetN} {t i j k r a b c d v : ℕ} {σ τ : Bits} {M : Mask}

abbrev Paths := ℕ → ℕ → Bits → Prop

/-- The reachable endpoints at each depth are chosen before the tail mask
and target. Since the endpoint determines every bit in the initial word,
the original prefix is fixed throughout all the tail choices. -/
def covers (P : Paths) (a b t i : ℕ) :=
  ∀ k : ℕ, ∃ W ⊆ descendants i k,
    2*((2:ℝ)^k - W.card)*(log t)^a ≤ 2^k ∧
    ∀ j∈W, ∀ M : Mask, allowed M b (scale t k) → ∀ E : Bits, binary E →
      ∃ x : Bits, binary x ∧ ∀ τ : Bits, follows M x τ → accurate M E τ ∧
        ∃ σ : Bits, binary σ ∧ branch i σ k = j ∧ (∀ l,σ (k+l)=τ l) ∧ P t i σ

lemma apply_cover {P : Paths} (ht : 1≤t) (hl : 4≤log t)
    (hi : i∈block t) (hv : i∉fence (fence D (b+3)) a t)
    (hP : ∀ σ : Bits, binary σ → Shadow.clear D t i σ → P t i σ) :
    covers P a b t i := by
  intro k
  refine ⟨reach (fence D (b+3)) t i k,inside,mass ht hi hv k,?_⟩
  intro j hj M hm E he
  have h₁ := desc_inside hi (inside hj)
  have h₂ := end_free hj
  have hs : 4 ≤ log (scale t k) := by linarith [scale_log hl k,Nat.cast_nonneg (α:=ℝ) k]
  refine ⟨guide D M E (b+3) (scale t k) j,guide_binary he D M (b+3) (scale t k) j,?_⟩
  intro τ hτ
  have hu : binary τ := fun l => (hτ l).1
  obtain ⟨σ,h₀,hat,htail,hclear⟩ := realize ht hl hi hj hu (guide_clear hs h₁ h₂ he hm hτ)
  exact ⟨guide_accuracy h₁ h₂ he hτ,σ,h₀,hat,htail,hP σ h₀ hclear⟩

def excluded (D : SetN) (a b : ℕ) := fence (fence D (b+3)) a

lemma sparse (h : Sparse 1 D) (a b : ℕ) : Sparse 1 (excluded D a b) :=
  sparse_fence (sparse_fence h _) _

lemma prefix_unique (hs : binary σ) (ht : binary τ)
    (h : branch i σ k = branch i τ k) :
    ∀ u<k, σ u=τ u := by
  induction k with
  | zero => intro u hu;omega
  | succ k ih =>
    rw [branch,branch] at h
    have h₀ := hs k
    have h₁ := ht k
    intro u hu
    rcases (show u=k ∨ u<k by omega) with rfl|hh
    · omega
    · exact ih (by omega) _ hh

#print axioms apply_cover
#print axioms sparse
#print axioms prefix_unique
end
end Barycenter.Forest
