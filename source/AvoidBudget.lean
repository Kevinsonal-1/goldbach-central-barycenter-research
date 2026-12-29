import AvoidTwo
namespace Barycenter.AvoidTwo
open Finset Filter Real BranchTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {t m y q l : ℕ} {S U : Finset ℕ}


/-- The exact simultaneous-avoidance threshold. This also allows nearly t^(1/12) forbidden primes. -/
def budget (t : ℕ) (S : Finset ℕ) (L : ℝ) :=
  (((S.card:ℝ)+1)*(256*L))^12 ≤ t

lemma under_budget {L : ℝ} (_ht : 1 ≤ t) (hl : 0 ≤ L) (hm : m ≤ 20*t)
    (hb : budget t S L) :
    ((S.card:ℝ)*((3+(if t<l^12 then m/l else 0) : ℕ):ℝ)+1)*L ≤ (t:ℝ)/8 := by
  have h : ((S.card:ℝ)+1)*(256*L) ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) (by positivity)
    unfold budget at hb
    exact hb.trans (by exact_mod_cast Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) t)
  have h₀ : 256*L ≤ (t:ℝ) := by
    exact (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))).trans h
  have h₁ : (S.card:ℝ)*(256*L) ≤ t :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans h
  rw [Nat.cast_add,Nat.cast_ofNat]
  split
  next hv =>
    have h₂ : (S.card:ℝ)*(256*L) ≤ l := by
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans ?_
      apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) (by positivity)
      unfold budget at hb
      exact hb.trans (by exact_mod_cast hv.le)
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (m/l))
    have h₄ : (l:ℝ) * ((m/l:ℕ):ℝ) ≤ 20*t := by
      exact_mod_cast (Nat.mul_div_le m l).trans hm
    linarith only [h₃,h₄,h₀,h₁,Nat.cast_nonneg (α:=ℝ) t]
  rw [Nat.cast_zero]
  linarith only [h₀,h₁,Nat.cast_nonneg (α:=ℝ) t]

theorem removal_budget {L : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ L) (hm : m ≤ 20*t)
    (hs : ∀ l∈S,l.Prime) (hb : budget t S L) (hU : U ⊆ tickets t m y) :
    (((U \ retained m y S U).card:ℝ)+1)*L ≤ (t:ℝ)/8 := by
  have he := (card_le_card (bad_union hs hU)).trans card_biUnion_le
  rcases S.eq_empty_or_nonempty with hS|hS
  · have hh : (U \ retained m y S U).card = 0 := by
      rw [hS,sum_empty] at he
      rw [hS]
      exact Nat.eq_zero_of_le_zero he
    have h₁ := under_budget ht hl hm hb (l:=1)
    rw [hh,Nat.cast_zero,zero_add,one_mul]
    simpa [hS] using h₁
  obtain ⟨l,hlS,hmax⟩ := exists_max_image S (fun p => (strikes m y p U).card) hS
  have hh := (he.trans (sum_le_sum hmax))
  rw [sum_const,smul_eq_mul] at hh
  have h₁ := hh.trans (Nat.mul_le_mul_left _ (strikes_count (hs l hlS) hU))
  have h₂ : ((U \ retained m y S U).card:ℝ) ≤
      (S.card:ℝ)*((3+(if t<l^12 then m/l else 0) : ℕ):ℝ) := by exact_mod_cast h₁
  exact (mul_le_mul_of_nonneg_right (add_le_add_left h₂ 1) hl).trans (under_budget ht hl hm hb)

lemma high_power {L : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ L) (h : (512*L)^156 ≤ (t:ℝ))
    (hk : S.card^13 ≤ t) : budget t S L := by
  let K := max 1 S.card
  have hK : K^13 ≤ t := by
    unfold K
    rcases le_total 1 S.card with he|he
    · simpa only [max_eq_right he] using hk
    rw [max_eq_left he,one_pow]
    exact ht
  have hs : S.card+1 ≤ K*2 := by unfold K;omega
  have h₀ : ((S.card:ℝ)+1)*(256*L) ≤ (K:ℝ)*(512*L) := by
    have h₁ : (S.card:ℝ)+1 ≤ (K:ℝ)*2 := by exact_mod_cast hs
    linarith only [mul_le_mul_of_nonneg_right h₁ hl]
  unfold budget
  refine (pow_le_pow_left₀ (by positivity) h₀ 12).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (13:ℕ) ≠ 0) (by positivity)
  rw [←pow_mul _ 12 13,mul_pow,show 12*13 = 156 from rfl]
  have hh : (K:ℝ)^156 ≤ (t:ℝ)^12 := by
    rw [show 156 = 13*12 from rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK) 12
  exact (mul_le_mul hh h (by positivity) (by positivity)).trans_eq (pow_succ (t:ℝ) 12).symm

theorem budget_automatic (C : ℝ) (hc : 0 ≤ C) (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ, S.card^13 ≤ t → budget t S (C*(log t)^A) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Twin.slow ((A+1)*156),hg.eventually_ge_atTop (512*C),eventually_ge_atTop (1:ℕ)]
    with t h hh ht S hk
  change 512*C ≤ log t at hh
  have hp := log_natCast_nonneg t
  apply high_power ht (by positivity) _ hk
  have hh' : 512 * (C*(log t)^A) ≤ (log t)^(A+1) := by
    rw [pow_succ' (log t) A,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (pow_nonneg hp _)
  have hu := pow_le_pow_left₀ (by positivity) hh' 156
  rw [←pow_mul (log t) (A+1) 156] at hu
  exact hu.trans h

#print axioms removal_budget
#print axioms budget_automatic
end
end Barycenter.AvoidTwo
