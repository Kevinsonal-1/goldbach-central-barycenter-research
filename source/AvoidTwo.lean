-- Quantitative simultaneous avoidance for triples of primes and one P₂.
-- Works uniformly for every subset U of the tickets, independently of sieve parameters.
import RichTwo

-- AvoidCost
namespace Barycenter.AvoidTwo
open Finset Filter Real BranchTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {t m y q l : ℕ} {S U : Finset ℕ}


def safe (m y q : ℕ) (S : Finset ℕ) :=
  ∀ l ∈ S, Nat.Coprime l q ∧ Nat.Coprime l (m-q) ∧ Nat.Coprime l (y-q) ∧
    Nat.Coprime l (m-(y-q))

def retained (m y : ℕ) (S U : Finset ℕ) := U.filter fun q => safe m y q S

def fourth (m y l : ℕ) (U : Finset ℕ) := U.filter fun q => l ∣ m-(y-q)

def strikes (m y l : ℕ) (U : Finset ℕ) :=
  insert l (insert (m-l) (insert (y-l) (fourth m y l U)))

lemma ticket_data (h : q ∈ tickets t m y) :
    q < m ∧ q ≤ y ∧ y-q < m ∧ q.Prime ∧ (m-q).Prime ∧ (y-q).Prime ∧ Chen.Strict2 t (m-(y-q)) := by
  obtain ⟨_,r,⟨h₁,h₂,h₃⟩,h₄,h₅,_,_,he,h₆⟩ := mem_filter.mp h
  rw [show y-q=r by omega]
  exact ⟨h₁,by omega,h₄,h₂,h₃,h₅,h₆⟩

lemma fourth_count (hl : l.Prime) (hU : U ⊆ tickets t m y) :
    (fourth m y l U).card ≤ m/l := by
  have h : (fourth m y l U).card ≤ (Ioc 0 (m/l)).card := by
    apply card_le_card_of_injOn (fun a => (m-(y-a))/l)
    · intro a ha
      obtain ⟨ha,hb⟩ := mem_filter.mp ha
      have hh := ticket_data (hU ha)
      have hv : 0 < m-(y-a) := lt_trans Nat.zero_lt_one hh.2.2.2.2.2.2.1
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hv hb) hl.pos,
        Nat.div_le_div_right (Nat.sub_le _ _)⟩
    intro a ha b hb he
    obtain ⟨ha,h₁⟩ := mem_filter.mp ha
    obtain ⟨hb,h₂⟩ := mem_filter.mp hb
    have h₃ := ticket_data (hU ha)
    have h₄ := ticket_data (hU hb)
    change (m-(y-a))/l = (m-(y-b))/l at he
    have h₅ : m-(y-a) = m-(y-b) := (Nat.div_mul_cancel h₁).symm.trans
      ((congrArg (· * l) he).trans (Nat.div_mul_cancel h₂))
    omega
  simpa using h

lemma fourth_none (hl : l.Prime) (hU : U ⊆ tickets t m y) (hb : l^12 ≤ t) :
    fourth m y l U = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  exact hb.not_gt ((ticket_data (hU ha)).2.2.2.2.2.2.2.2 l hl h)

lemma strikes_count (hl : l.Prime) (hU : U ⊆ tickets t m y) :
    (strikes m y l U).card ≤ 3+(if t<l^12 then m/l else 0) := by
  have h : (fourth m y l U).card ≤ if t<l^12 then m/l else 0 := by
    split
    · exact fourth_count hl hU
    next he => rw [fourth_none hl hU (le_of_not_gt he),card_empty]
  unfold strikes
  have h₁ := card_insert_le (y-l) (fourth m y l U)
  have h₂ := card_insert_le (m-l) (insert (y-l) (fourth m y l U))
  have h₃ := card_insert_le l (insert (m-l) (insert (y-l) (fourth m y l U)))
  omega

lemma bad_union (hs : ∀ l∈S,l.Prime) (hU : U ⊆ tickets t m y) :
    U \ retained m y S U ⊆ S.biUnion (fun l => strikes m y l U) := by
  intro a ha
  obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
  have hc : ¬safe m y a S := fun h => hb (mem_filter.mpr ⟨ha,h⟩)
  obtain ⟨l,hl,h⟩ := not_forall.mp hc |>.imp fun _ hu => not_forall.mp hu
  have hp := hs l hl
  obtain ⟨h₁,h₂,_,h₃,h₄,h₅,_⟩ := ticket_data (hU ha)
  apply mem_biUnion.mpr
  refine ⟨l,hl,?_⟩
  simp only [strikes,mem_insert,fourth,mem_filter]
  by_contra! hn
  apply h
  refine ⟨hp.coprime_iff_not_dvd.mpr (fun he => hn.1 ((Nat.prime_dvd_prime_iff_eq hp h₃).mp he).symm),
    hp.coprime_iff_not_dvd.mpr (fun he => hn.2.1 ?_),hp.coprime_iff_not_dvd.mpr (fun he => hn.2.2.1 ?_),
    hp.coprime_iff_not_dvd.mpr (hn.2.2.2 ha)⟩
  · have := (Nat.prime_dvd_prime_iff_eq hp h₄).mp he
    omega
  have := (Nat.prime_dvd_prime_iff_eq hp h₅).mp he
  omega

#print axioms strikes_count
#print axioms bad_union
end
end Barycenter.AvoidTwo

-- AvoidScale
namespace Barycenter.AvoidTwo
open Finset Filter Real BranchTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
variable {t m y q l : ℕ} {S U : Finset ℕ}


lemma base_scale (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, (256 * (log t)^A)^24 ≤ (t:ℝ) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Twin.slow ((A+1)*24),hg.eventually_ge_atTop 256] with t h hh
  change 256 ≤ log t at hh
  have hp : 0 < log t := by linarith
  have hh' : 256 * (log t)^A ≤ (log t)^(A+1) := by
    rw [pow_succ' (log t) A]
    exact mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le _)
  have hu := pow_le_pow_left₀ (by positivity) hh' 24
  rw [←pow_mul (log t) (A+1) 24] at hu
  exact hu.trans h

lemma low_cost {K : ℕ} {L : ℝ} (ht : 1 ≤ t) (_hl : 0 ≤ L) (hL : (256*L)^24 ≤ (t:ℝ))
    (hk : K^24 ≤ t) :
    (K:ℝ) * (256*L) ≤ t ∧ (∀ l : ℕ, t < l^12 → (K:ℝ) * (256*L) ≤ l) := by
  have he : ((K:ℝ)*(256*L))^24 ≤ (t:ℝ)^2 := by
    rw [mul_pow,sq (t:ℝ)]
    exact mul_le_mul (by exact_mod_cast hk) hL (by positivity) (by positivity)
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (24:ℕ) ≠ 0) (by positivity)
    exact he.trans (pow_le_pow_right₀ (by exact_mod_cast ht) (by decide))
  intro l hv
  apply le_of_pow_le_pow_left₀ (by decide : (24:ℕ) ≠ 0) (by positivity)
  refine he.trans ?_
  rw [show 24=12*2 from rfl,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hv.le) _

lemma cost_sum {K : ℕ} {L : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ L) (hL : (256*L)^24 ≤ (t:ℝ))
    (hk : K^24 ≤ t) (hm : m ≤ 20*t) :
    ((K:ℝ)*((3+(if t<l^12 then m/l else 0) : ℕ):ℝ)+1)*L ≤ (t:ℝ)/8 := by
  obtain ⟨h₁,h₂⟩ := low_cost ht hl hL hk
  have h₀ := (low_cost ht hl hL (K:=1) (by rw [one_pow];exact ht)).1
  rw [Nat.cast_one,one_mul] at h₀
  rw [Nat.cast_add,Nat.cast_ofNat]
  split
  next hv =>
    have h₃ := mul_le_mul_of_nonneg_right (h₂ l hv) (Nat.cast_nonneg (α:=ℝ) (m/l))
    have h₄ : (l:ℝ) * ((m/l:ℕ):ℝ) ≤ 20*t := by
      exact_mod_cast (Nat.mul_div_le m l).trans hm
    linarith only [h₃,h₄,h₀,h₁,Nat.cast_nonneg (α:=ℝ) t]
  rw [Nat.cast_zero]
  linarith only [h₀,h₁,Nat.cast_nonneg (α:=ℝ) t]

#print axioms cost_sum
end
end Barycenter.AvoidTwo

-- AvoidRemove
namespace Barycenter.AvoidTwo
open Finset Filter Real BranchTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {t m y q l : ℕ} {S U : Finset ℕ}


theorem removal (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, m ≤ 20*t →
    ∀ S U : Finset ℕ, (∀ l∈S,l.Prime) → S.card^24 ≤ t → U ⊆ tickets t m y →
    (((U \ retained m y S U).card:ℝ)+1)*(log t)^A ≤ (t:ℝ)/8 := by
  filter_upwards [base_scale A,eventually_ge_atTop (1:ℕ)] with t hL ht m y hm S U hs hk hU
  have hl : 0 ≤ (log t)^A := pow_nonneg (log_natCast_nonneg t) _
  have he := (card_le_card (bad_union hs hU)).trans card_biUnion_le
  rcases S.eq_empty_or_nonempty with hS|hS
  · have hh : (U \ retained m y S U).card = 0 := by
      rw [hS,sum_empty] at he
      rw [hS]
      exact Nat.eq_zero_of_le_zero he
    rw [hh,Nat.cast_zero,zero_add,one_mul]
    have h₁ := cost_sum ht hl hL (K:=0) (by simp) hm (l:=1)
    simpa using h₁
  obtain ⟨l,hlS,hmax⟩ := exists_max_image S (fun p => (strikes m y p U).card) hS
  have hh := (he.trans (sum_le_sum hmax))
  rw [sum_const,smul_eq_mul] at hh
  have h₁ := hh.trans (Nat.mul_le_mul_left _ (strikes_count (hs l hlS) hU))
  have h₂ : ((U \ retained m y S U).card:ℝ) ≤
      (S.card:ℝ)*((3+(if t<l^12 then m/l else 0) : ℕ):ℝ) := by exact_mod_cast h₁
  exact (mul_le_mul_of_nonneg_right (add_le_add_left h₂ 1) hl).trans (cost_sum ht hl hL hk hm)

theorem lost_allowance :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, m ≤ 20*t →
    ∀ S U : Finset ℕ, (∀ l∈S,l.Prime) → S.card^24 ≤ t → U ⊆ tickets t m y →
    (U.card:ℝ)+1 ≤ (retained m y S U).card + allowance t / 8 := by
  filter_upwards [removal 12,eventually_ge_atTop (2:ℕ)] with t h ht m y hm S U hs hk hU
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  have he := h m y hm S U hs hk hU
  have hh : ((U \ retained m y S U).card:ℝ) + (retained m y S U).card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show retained m y S U ⊆ U from filter_subset _ _)
  have ha : ((U \ retained m y S U).card:ℝ)+1 ≤ allowance t / 8 := by
    unfold allowance
    rw [div_right_comm,le_div_iff₀ (by positivity)]
    exact he
  linarith only [hh,ha]

theorem retained_lower :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, m ≤ 20*t →
    ∀ S U : Finset ℕ, (∀ l∈S,l.Prime) → S.card^24 ≤ t → U ⊆ tickets t m y →
    allowance t / 2 ≤ (U.card:ℝ)+1 → allowance t / 4 ≤ ((retained m y S U).card:ℝ) := by
  filter_upwards [lost_allowance] with t h m y hm S U hs hk hU hu
  have hp : 0 ≤ allowance t := by unfold allowance; positivity
  linarith only [h m y hm S U hs hk hU,hu,hp]

theorem rich_lower :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, m ≤ 20*t →
    ∀ S : Finset ℕ, (∀ l∈S,l.Prime) → S.card^24 ≤ t → rich t m y →
    allowance t / 2 ≤ ((retained m y S (tickets t m y)).card:ℝ) := by
  filter_upwards [lost_allowance] with t h m y hm S hs hk hr
  have hp : 0 ≤ allowance t := by unfold allowance; positivity
  unfold rich at hr
  linarith only [h m y hm S (tickets t m y) hs hk (Subset.refl _),hr,hp]

#print axioms removal
#print axioms lost_allowance
#print axioms retained_lower
#print axioms rich_lower
end
end Barycenter.AvoidTwo
