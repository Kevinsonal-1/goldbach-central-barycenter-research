-- Exact decomposition of the composite candidates into short congruence classes.
import ParityCore
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


variable {l a b : ℕ}

def smallPrimes (t m : ℕ) := (Nat.primesLE m.sqrt).filter fun l => t < l^12

def struck (m y q l : ℕ) : Prop := y ≡ q+m [MOD l] ∧ l*l ≤ fourth m y q

def bucket (t m y l : ℕ) := (tickets t m y).filter fun q => struck m y q l

def hits (t m y l : ℕ) : ℝ := (bucket t m y l).card

def semis (t m y : ℕ) := ∑ l∈smallPrimes t m,hits t m y l

lemma small_info (h : l∈smallPrimes t m) : l.Prime ∧ l ≤ m.sqrt ∧ t<l^12 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  have hv := Nat.mem_primesLE.mp h₁
  exact ⟨hv.2,hv.1,h₂⟩

lemma strike_iff (h : q∈tickets t m y) :
    struck m y q l ↔ l ∣ fourth m y q ∧ l*l ≤ fourth m y q := by
  obtain ⟨_,h₁,_,_,_,h₂,_⟩ := ticket_info h
  rw [struck,Nat.modEq_iff_dvd' (by omega : y ≤ q+m),show q+m-y=fourth m y q by unfold fourth;omega]

lemma miss_prime (h : q∈tickets t m y) (hp : (fourth m y q).Prime)
    (hl : l∈smallPrimes t m) : ¬struck m y q l := by
  intro hs
  obtain ⟨hd,hv⟩ := (strike_iff h).mp hs
  have h₁ := (Nat.prime_dvd_prime_iff_eq (small_info hl).1 hp).mp hd
  rw [h₁] at hv
  exact (Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos).not_ge (by simpa only [mul_one] using hv)

lemma first_factor (ha : a.Prime) (hb : b.Prime) (hle : a ≤ b) (he : a*b=s)
    (hl : l.Prime) (hd : l ∣ s) (hv : l*l ≤ s) : l=a := by
  rw [←he] at hd hv
  rcases hl.dvd_mul.mp hd with hd|hd
  · exact (Nat.prime_dvd_prime_iff_eq hl ha).mp hd
  have h₁ := (Nat.prime_dvd_prime_iff_eq hl hb).mp hd
  rw [h₁] at hv
  have h₂ : b ≤ a := Nat.le_of_mul_le_mul_right hv hb.pos
  exact h₁.trans (Nat.le_antisymm h₂ hle)

lemma composite_sorted (h : Strict2 t s) (hn : ¬s.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a*b=s ∧ t<a^12 := by
  obtain ⟨a,b,ha,hb,he,_,ha',hb'⟩ := split_composite h hn
  rcases le_total a b with hh|hh
  · exact ⟨a,b,ha,hb,hh,he,ha'⟩
  exact ⟨b,a,hb,ha,hh,(Nat.mul_comm _ _).trans he,hb'⟩

lemma one_hit (h : q∈tickets t m y) (hn : ¬(fourth m y q).Prime) :
    ∃ a : ℕ, ((smallPrimes t m).filter fun l => struck m y q l) = {a} := by
  obtain ⟨a,b,ha,hb,hle,he,ha'⟩ := composite_sorted (ticket_info h).2.2.2.2.2.2 hn
  have hv : a*a ≤ fourth m y q := (Nat.mul_le_mul_left a hle).trans_eq he
  have hi : a∈smallPrimes t m :=
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr (hv.trans (Nat.sub_le _ _)),ha⟩,ha'⟩
  refine ⟨a,?_⟩
  ext l
  rw [mem_singleton,mem_filter,strike_iff h]
  constructor
  · rintro ⟨hl,hd,hv'⟩
    exact first_factor ha hb hle he (small_info hl).1 hd hv'
  rintro rfl
  exact ⟨hi,by rw [←he];exact dvd_mul_right _ _,hv⟩

lemma hit_card (h : q∈tickets t m y) :
    2 * ((((smallPrimes t m).filter fun l => struck m y q l).card):ℝ) =
      1 + liouvilleSign (fourth m y q) := by
  rw [sign_formula (ticket_info h).2.2.2.2.2.2]
  split
  next hp =>
    have hh : ((smallPrimes t m).filter fun l => struck m y q l) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro l hl
      exact miss_prime h hp (mem_filter.mp hl).1 (mem_filter.mp hl).2
    simp [hh]
  next hn =>
    obtain ⟨a,ha⟩ := one_hit h hn
    norm_num [ha]

theorem semi_identity (t m y : ℕ) : 2*semis t m y = T t m y + S t m y := by
  have hs := sum_congr (s₁:=tickets t m y) rfl (fun q hq => hit_card hq)
  rw [sum_add_distrib,←mul_sum] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  rw [←show 2 * ∑ q∈tickets t m y, ((((smallPrimes t m).filter fun l =>
        struck m y q l).card):ℝ) = T t m y + S t m y from hs]
  unfold semis hits bucket
  simp only [card_filter,Nat.cast_sum]
  rw [sum_comm]

theorem prime_plus_semi (t m y : ℕ) :
    ((trueSet t m y).card:ℝ) + semis t m y = T t m y := by
  linarith only [identity t m y,semi_identity t m y]

#print axioms one_hit
#print axioms semi_identity
#print axioms prime_plus_semi
end
end Barycenter.Parity
