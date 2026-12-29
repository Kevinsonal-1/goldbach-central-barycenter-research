import ForestRoots
namespace Barycenter.Forest
open Finset Real Filter Shadow P2Rows Barycenter.Alignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {D : SetN} {t i j k r a b c d v u : ℕ} {E σ τ : Bits} {M : Mask} {X : Finset ℕ}

-- Adapt the one-root Alignment state to arbitrary finite, separated sets.
def jointState (D : SetN) (M : Mask) (E : Bits) (b t : ℕ) (X : Finset ℕ) : ℕ → Finset ℕ × ℕ
  | 0 => (X,0)
  | k+1 =>
    let z := jointState D M E b t X k
    let y := pickBit D b (scale t k) z.1 (openSteps M k) z.2 (E k)
    if M k then (both z.1,z.2)
    else (fork z.1 y,z.2 + if y=E k then 1 else 0)

def jointGuide (D : SetN) (M : Mask) (E : Bits) (b t : ℕ) (X : Finset ℕ) (k : ℕ) :=
  let z := jointState D M E b t X k
  pickBit D b (scale t k) z.1 (openSteps M k) z.2 (E k)

lemma jointGuide_binary (he : binary E) (D : SetN) (M : Mask) (b t : ℕ) (X : Finset ℕ) :
    binary (jointGuide D M E b t X) := fun k => pick_binary (he k) ..

lemma jointState_slack (hX : slack D b t X 0 0)
    (he : binary E) (M : Mask) (k : ℕ) :
    let z := jointState D M E b t X k
    slack D b (scale t k) z.1 (openSteps M k) z.2 := by
  induction k with
  | zero => simpa only [jointState,scale,openSteps,pow_zero,one_mul] using hX
  | succ k ih =>
    rw [scale_succ,jointState,openSteps]
    dsimp only
    split
    · exact slack_both ih
    exact pick_slack (he k) ih

lemma jointState_card (D : SetN) (M : Mask) (E : Bits) (b t : ℕ) (X : Finset ℕ) (k : ℕ) :
    (jointState D M E b t X k).1.card = width M k * X.card := by
  induction k with
  | zero => simp [jointState,width]
  | succ k ih =>
    rw [jointState,width]
    split <;> simp only [both_count,fork_count,ih,mul_assoc]

lemma jointState_hits (hs : follows M (jointGuide D M E b t X) σ) (k : ℕ) :
    hits M E σ k = (jointState D M E b t X k).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [jointState,hits]
    split
    · exact ih
    next h =>
      rw [ih,(hs k).2 (by simpa using h)]
      rfl

lemma jointState_contains (hi : i∈X) (hs : follows M (jointGuide D M E b t X) σ) (k : ℕ) :
    branch i σ k ∈ (jointState D M E b t X k).1 := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    rw [branch,jointState]
    split
    · have he := (hs k).1
      rcases (show σ k = 0 ∨ σ k = 1 by omega) with hh|hh
      · rw [hh]
        exact mem_union_left _ (mem_image.mpr ⟨_,ih,rfl⟩)
      rw [hh]
      exact mem_union_right _ (mem_image.mpr ⟨_,ih,rfl⟩)
    next h =>
      rw [(hs k).2 (by simpa using h)]
      exact mem_image.mpr ⟨_,ih,rfl⟩


lemma start_many (hx : X.Nonempty) (hi : X ⊆ block t)
    (hv : ∀ i∈X, i∉fence D b t) : slack D b t X 0 0 := by
  intro d
  calc
    load D b t X d < ∑ _i∈X, (1:ℝ) := by
      apply sum_lt_sum_of_nonempty hx
      intro i h
      have hu := light_start (hi h) (hv i h) d
      rw [load,sum_singleton,card_singleton,Nat.cast_one] at hu
      linarith only [hu]
    _ = _ := by simp [allowance]

theorem shared (ht : 1≤t) (hl : 4≤log t) (hx : X.Nonempty)
    (hi : X ⊆ block t) (hc : (X.card:ℝ) ≤ (log t)^c)
    (hv : ∀ i∈X, i∉fence D (b+c+3) t) (hm : allowed M b t) (he : binary E) :
    ∃ x : Bits, binary x ∧ ∀ σ : Bits, follows M x σ →
      accurate M E σ ∧ ∀ i∈X, Shadow.clear D t i σ := by
  have hh := start_many hx hi hv
  refine ⟨jointGuide D M E (b+c+3) t X,jointGuide_binary he D M (b+c+3) t X,?_⟩
  intro σ hs
  constructor
  · apply accuracy
    intro k
    rw [jointState_hits hs]
    exact slack_pos (jointState_slack hh he M k)
  intro i hit k
  have hr := hit_range M E σ k
  rw [jointState_hits hs] at hr
  refine slack_safe (jointState_slack hh he M k)
    (allowance_upper hl hr.1 hr.2) ?_ (jointState_contains hit hs k)
  rw [jointState_card,Nat.cast_mul,pow_add]
  have hs' : t ≤ scale t k := by
    unfold scale
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hu := log_le_log (by positivity : (0:ℝ)<t) (Nat.cast_le.mpr hs')
  exact mul_le_mul (hm k) (hc.trans (pow_le_pow_left₀ (log_natCast_nonneg _) hu c))
    (Nat.cast_nonneg _) (pow_nonneg (log_natCast_nonneg _) _)

#print axioms jointState_card
#print axioms jointState_contains
#print axioms start_many
#print axioms shared
end
end Barycenter.Forest
