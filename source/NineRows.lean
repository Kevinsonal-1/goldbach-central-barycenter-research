import NinePool
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open RowsPrime Rect
variable {r y j : ℕ}

def options := (Icc (1:ℕ) 2) ×ˢ (range 2) ×ˢ (range 7)
def invalid (t : ℕ) (b : ℕ × ℕ × ℕ) :=
  (sparse t (6*t) (fibers t b.1 b.2.1 b.2.2)).image (fun m => m/2-b.2.1)
def failures (t : ℕ) := options.biUnion (invalid t)

lemma pattern_coprime (hr : r∈Icc 1 2) : r.Coprime 3 := by
  have := mem_Icc.mp hr
  rcases (by omega : r=1 ∨ r=2) with rfl|rfl <;> decide

lemma invalid_bound (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ b∈options,
      ((invalid t b).card:ℝ)*(log t)^A ≤ 16*t := by
  filter_upwards [primes_many,sparse_bound (A+1),eventually_ge_atTop (1:ℕ)]
    with t hp hs ht b hb
  let Y := fibers t b.1 b.2.1 b.2.2
  have hy : (t:ℝ) ≤ 16 * Y.card * log t := by
    rw [show Y = fibers t b.1 b.2.1 b.2.2 from rfl,fibers_card]
    exact hp _ (pattern_coprime (mem_product.mp hb).1)
  have hh := hs (6*t) (by omega) (by omega) Y
  have hv : ((invalid t b).card:ℝ) ≤ (sparse t (6*t) Y).card := by
    exact_mod_cast (show (invalid t b).card ≤ (sparse t (6*t) Y).card from card_image_le)
  have hl := log_natCast_nonneg t
  refine (mul_le_mul_of_nonneg_right hv (pow_nonneg hl A)).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t:ℝ))
  rw [pow_succ] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hy (show
    0 ≤ ((sparse t (6*t) Y).card:ℝ)*(log t)^A by positivity)]

theorem failures_bound (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((failures t).card:ℝ)*(log t)^A ≤ t := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [invalid_bound (A+1),hg.eventually_ge_atTop (options.card*(16:ℝ)),
    eventually_ge_atTop (2:ℕ)] with t hs hh ht
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  have hU : ((failures t).card:ℝ) ≤ ∑ b∈options,((invalid t b).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=options) (t:=invalid t))
  have h := sum_le_sum hs
  rw [←sum_mul,sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ hl
  rw [mul_assoc,←pow_succ]
  refine (mul_le_mul_of_nonneg_right hU (by positivity)).trans (h.trans ?_)
  change (options.card:ℝ)*16 ≤ log t at hh
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg t)]

lemma not_sparse (hn : n∉failures t) (hr : r∈Icc 1 2) (he : e ≤ 1) (hj : j ≤ 6) :
    2*n+2*e∉sparse t (6*t) (fibers t r e j) := by
  intro h
  apply hn
  have hb : (r,e,j)∈options := mem_product.mpr
    ⟨hr,mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩⟩
  exact mem_biUnion.mpr ⟨(r,e,j),hb,mem_image.mpr ⟨_,h,by dsimp;omega⟩⟩

#print axioms failures_bound
#print axioms not_sparse
end
end Barycenter.RowEight.Nine
