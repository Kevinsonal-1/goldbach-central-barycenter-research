import AbundantTwo
import AvoidTwo

namespace Barycenter.P2
open Finset Real Filter Triple Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
variable {t n p e y m : ℕ}

open AbundantTwo
variable {q u : ℕ}

def splitPrime (u : ℕ) :=
  u.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ u = a*b

lemma split_of_nonsquare (h : Strict2 t u) (hu : ¬ ∃ a : ℕ, u=a^2) :
    splitPrime u := by
  obtain ⟨h₀,hl,_⟩ := h
  have he := Nat.prod_primeFactorsList (show u ≠ 0 by omega)
  have hp : ∀ a∈u.primeFactorsList, Nat.Prime a := fun _ ha => Nat.prime_of_mem_primeFactorsList ha
  generalize u.primeFactorsList = l at he hl hp
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
  · simp at he
    omega
  · simp at he
    exact Or.inl (he ▸ hp a (by simp))
  · simp at he
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    rcases lt_trichotomy a b with hab|hab|hab
    · exact Or.inr ⟨a,b,ha,hb,hab,he.symm⟩
    · exact False.elim (hu ⟨a,by rw [← he,hab,sq]⟩)
    · exact Or.inr ⟨b,a,hb,ha,hab,by rw [← he,mul_comm]⟩
  · simp at hl

def distinctFactors (t m y : ℕ) :=
  (tickets t m y).filter fun q => ¬∃ a : ℕ, m-(y-q)=a^2

lemma squares_count (t m y : ℕ) :
    (tickets t m y \ distinctFactors t m y).card ≤ Nat.sqrt m + 1 := by
  let V := (range (Nat.sqrt m+1)).image fun a => y-(m-a^2)
  suffices tickets t m y \ distinctFactors t m y ⊆ V from
    (card_le_card this).trans (card_image_le.trans (card_range _).le)
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hq
  have h₃ : ∃ a : ℕ, m-(y-q)=a^2 :=
    by_contra fun ht => h₂ (mem_filter.mpr ⟨h₁,ht⟩)
  obtain ⟨a,ha⟩ := h₃
  obtain ⟨_,hy,hr,_⟩ := AvoidTwo.ticket_data (q:=q) (y:=y) (m:=m) (t:=t) h₁
  have hh : a ≤ Nat.sqrt m := Nat.le_sqrt'.mpr (by omega)
  exact mem_image.mpr ⟨a,mem_range.mpr (by omega),by omega⟩

lemma square_loss : ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, m ≤ 20*t →
    ((tickets t m y \ distinctFactors t m y).card:ℝ)*10^14*(log t)^4 ≤ (t:ℝ) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Twin.slow 10,hg.eventually_ge_atTop (100*10^14),
      eventually_ge_atTop (1:ℕ)] with t hv hl ht m y hm
  change 100*10^14 ≤ log t at hl
  have hl' : 0 < log t := by linarith
  have hs : ((Nat.sqrt m:ℝ)+1)^2 ≤ 100*t := by
    have h : (Nat.sqrt m+1)^2 ≤ 100*t := by nlinarith [Nat.sqrt_le' m]
    exact_mod_cast h
  have hh : (100*10^14*(log t)^4)^2 ≤ (t:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hl
      (by positivity : 0 ≤ (log t)^4)) 2).trans ?_
    rw [← pow_succ',← pow_mul]
    exact hv
  have ha : ((tickets t m y \ distinctFactors t m y).card:ℝ) ≤ (Nat.sqrt m:ℝ)+1 := by
    exact_mod_cast squares_count t m y
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  have hw := mul_le_mul ((pow_le_pow_left₀ (by positivity) ha 2).trans hs) hh
    (by positivity) (by positivity)
  linarith only [hw,sq_nonneg (t:ℝ)]

#print axioms split_of_nonsquare
#print axioms square_loss
end
end Barycenter.P2
