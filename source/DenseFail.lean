import DenseRect
namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open RowsPrime (goal)
open RowEight.Boost (power)

def failed (t e j n p : ℕ) := strip t n ∧ p∈block Nat.Prime t n (p%3) ∧
  lane (n%3) (p%3) = j ∧ p∉choices Nat.Prime t n (p%3) e
def bad (t e j : ℕ) := edges (failed t e j) (rows t) (columns t)

lemma failed_info (ht : 32 ≤ t) (he : e ≤ 1)
    (hf : failed t e j n p) :
    let m := 2*n+2*e
    let y := goal e j p
    (Triple.box t (11*t) m y ∧ Clean m y) ∧
      4000000000*(log t)^4*hits t (11*t) m y < power m*t := by
  obtain ⟨hn,hp,rfl,h⟩ := hf
  have hh := block_info ht hn hp he
  refine ⟨⟨hh.1,hh.2.1⟩,lt_of_not_ge ?_⟩
  intro hi
  exact h (mem_filter.mpr ⟨hp,mem_filter.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,hi⟩⟩)

lemma bad_budget (ht : 32 ≤ t) (he : e ≤ 1) (hj : j ≤ 6)
    (ha : ∀ Q : ℕ → ℕ → Prop, Rectangles Q t a) :
    ((bad t e j).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  let F := cells (failed t e j) (rows t) (columns t) e j
  have hb (x : ℕ × ℕ) (hx : x∈F) :
      (Triple.box t (11*t) x.1 x.2 ∧ Clean x.1 x.2) ∧
        4000000000*(log t)^4*hits t (11*t) x.1 x.2 < power x.1*t := by
    obtain ⟨⟨n,p⟩,hp,rfl⟩ := mem_image.mp hx
    exact failed_info ht he (mem_filter.mp hp).2
  have hc : F.card = (bad t e j).card :=
    card_image_of_injOn (inj_project (by omega : 16 ≤ t) (Subset.refl (columns t)) _ _ e j)
  rw [←hc]
  by_cases hh : F.Nonempty
  · by_contra! hw
    have h₁ := ha (failed t e j) (rows t) (Subset.refl _) (columns t) (Subset.refl _)
      e he j hj (fun x hx => (hb x hx).1) hw.le
    have h₂ := sum_lt_sum_of_nonempty hh (fun x hx => (hb x hx).2)
    rw [←mul_sum,←sum_mul] at h₂
    change weight F*t ≤ 2000000000*(log t)^4*picked F t (11*t) at h₁
    change 4000000000*(log t)^4*picked F t (11*t) < weight F*t at h₂
    have hp : 0 ≤ picked F t (11*t) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith only [h₁,h₂,show 0 ≤ (log t)^4*picked F t (11*t) by positivity]
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,zero_mul]
  positivity

def options := range 2 ×ˢ range 7
def discarded (t : ℕ) := options.biUnion fun x => bad t x.1 x.2

theorem discarded_bound (hs : Transfer.IntervalEstimate) (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((discarded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [dense_rectangles hs (A+1),hg.eventually_ge_atTop (options.card:ℝ),
    eventually_ge_atTop (32:ℕ)] with t ha ho ht
  have hh : ∀ b∈options, ((bad t b.1 b.2).card:ℝ)*(log t)^(A+1) ≤ (t:ℝ)^2 := by
    intro b hb
    have := mem_range.mp (mem_product.mp hb).1
    have := mem_range.mp (mem_product.mp hb).2
    exact bad_budget ht (by omega) (by omega) ha
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hc : ((discarded t).card:ℝ) ≤ ∑ b∈options,((bad t b.1 b.2).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=options) (t:=fun b => bad t b.1 b.2))
  have hb := sum_le_sum hh
  rw [←sum_mul,sum_const,nsmul_eq_mul] at hb
  change (options.card:ℝ) ≤ log t at ho
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,←pow_succ]
  linarith only [hb,mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le (A+1)),
    mul_le_mul_of_nonneg_right ho (sq_nonneg (t:ℝ))]

#print axioms bad_budget
#print axioms discarded_bound
end
end Barycenter.ShiftMatrix.Dense
