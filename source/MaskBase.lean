import MaskLane
namespace Barycenter.ShiftMatrix
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open Diagonal

lemma abundant_heads (ht : 32 ≤ t) (hn : strip t n) (h : n ∉ Twin.holes (18*t)) :
    (t:ℝ) ≤ 16 * (heads (6*t) n).card * (log t)^2 := by
  obtain ⟨h₁,h₂,he⟩ := hn
  have hb : ¬Thin (6*t) n := by
    intro hd
    apply h
    refine mem_biUnion.mpr ⟨16,mem_Icc.mpr (by decide),?_⟩
    rw [show Twin.scale (18*t) 16=6*t by unfold Twin.scale;omega]
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),he,by omega,by omega,hd⟩
  unfold Thin at hb
  have ha := le_of_not_gt hb
  have hc : ((6*t:ℕ):ℝ) ≤ (t:ℝ)^2 := by
    exact_mod_cast (show 6*t ≤ t^2 by nlinarith)
  have hl := log_le_log (by positivity) hc
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg (6*t)) hl 2)
    (by positivity : 0 ≤ 16*((heads (6*t) n).card:ℝ))
  push_cast at ha hh
  linarith only [ha,hh,Nat.cast_nonneg (α:=ℝ) t]

lemma max_block (hQ : ∀ p : ℕ, p.Prime → Q p) (hn : strip t n) :
    ∃ r∈range 3, (heads (6*t) n).card ≤ 3*(block Q t n r).card := by
  have hs : heads (6*t) n ⊆ (range 3).biUnion (block Q t n) := by
    intro p hp
    obtain ⟨hm,hl,h₁,h₂⟩ := mem_filter.mp hp
    have := mem_Icc.mp hm
    have := hn.1
    refine mem_biUnion.mpr ⟨p%3,mem_range.mpr (by omega),?_⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),h₁,rfl⟩,hl,hQ _ h₂⟩
  obtain ⟨r,hr,hh⟩ := exists_max_image (range 3) (fun i => (block Q t n i).card)
    ⟨0,mem_range.mpr (by decide)⟩
  refine ⟨r,hr,(card_le_card hs).trans (card_biUnion_le.trans ?_)⟩
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,smul_eq_mul,card_range]

lemma abundant_block (hQ : ∀ p : ℕ, p.Prime → Q p) (ht : 32 ≤ t)
    (hn : strip t n) (h : n ∉ Twin.holes (18*t)) :
    ∃ r∈range 3, (t:ℝ) ≤ 64 * (block Q t n r).card * (log t)^2 := by
  obtain ⟨r,hr,hc⟩ := max_block hQ hn
  refine ⟨r,hr,(abundant_heads ht hn h).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  exact_mod_cast (show 16*(heads (6*t) n).card ≤ 64*(block Q t n r).card by omega)

lemma binary_holes (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((Twin.holes (18*t)).card:ℝ)*(log t)^A ≤ 18*t := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (Twin.exceptions A)
  filter_upwards [eventually_ge_atTop (k+1)] with t ht
  have hh := hk (18*t) (by omega)
  have hl := log_le_log (by exact_mod_cast (show 0<t by omega) : 0 < (t:ℝ))
    (by exact_mod_cast (show t ≤ 18*t by omega) : (t:ℝ) ≤ ((18*t:ℕ):ℝ))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg t) hl A)
    (Nat.cast_nonneg _)).trans (hh.trans_eq ?_)
  push_cast
  rfl

#print axioms abundant_block
#print axioms binary_holes
end
end Barycenter.ShiftMatrix
