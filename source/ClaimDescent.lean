-- The conditional descent uses the original formulation Claim in TwoPrimes.
-- Finite masks and base coverage from this project's separate Audit file.
import TwoPrimes
namespace Barycenter
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def cap : ℕ := 524288
def ones : ℕ := (1 <<< cap)-1
def runMask (d : ℕ) : ℕ :=
  let z := ((1 <<< ((cap/d+1)*d))-1)/((1 <<< d)-1)
  if z%2 = 1 ∧ z ||| ((z <<< d) &&& ones) = z then z else ones

def bad : ℕ → ℕ
  | 0 => 3
  | k+1 => bad k ||| (runMask (k+2) <<< (2*(k+2)))

def primes : ℕ := ones ^^^ (bad 723 &&& ones)
def smallList : List ℕ := [2, 3, 7, 5, 79, 11, 61, 197, 43, 359, 97, 151, 251, 829, 983, 599, 1307, 1831, 103, 3191, 23, 109, 2999, 127, 107, 1103, 1861, 3943, 2789, 37, 347, 769, 73, 4999, 4751, 4073, 2851, 4481, 3557, 47, 937, 3271, 643, 487, 5333, 3119, 1481, 367]
def centralList : List ℕ := [141497, 133873, 139591, 135599, 138937, 138323, 139301, 132439, 136537, 131171, 139409, 135893, 138841, 141649, 138977, 134093, 140207, 141079, 137143, 132607, 136811, 137791, 136463, 140863, 132739, 138967, 134039, 134339, 136813, 136421, 132157, 140897, 135589, 131701, 132721, 136523, 136511, 140759, 136217, 136273, 131933, 140779, 138407, 132109, 137201, 134399, 138337, 137983, 133831, 133633, 131213, 131357]

def covers : List ℕ → ℕ
  | [] => 0
  | x::xs => (if primes.testBit x then primes <<< x else 0) ||| covers xs

def target (lo hi : ℕ) : ℕ :=
  (runMask 2 &&& ((1 <<< hi)-1)) ^^^ (runMask 2 &&& ((1 <<< lo)-1))

theorem cover_base : covers centralList &&& target 262144 524288 = target 262144 524288 := by
  decide +kernel

theorem cover_small : covers smallList &&& target 4 262144 = target 4 262144 := by
  decide +kernel

theorem ones_bit {n : ℕ} (hn : n < cap) : ones.testBit n = true := by
  simp [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hn]

lemma runMask_bit {d n : ℕ} (hn : n < cap) (hd : d ∣ n) :
    (runMask d).testBit n = true := by
  unfold runMask
  dsimp only
  split
  · rename_i h
    generalize ((1 <<< ((cap/d+1)*d))-1)/((1 <<< d)-1) = z at *
    obtain ⟨hb,hs⟩ := h
    obtain ⟨k,rfl⟩ := hd
    induction k with
    | zero => simp [Nat.testBit_zero,hb]
    | succ k ih =>
      rw [Nat.mul_succ] at hn ⊢
      specialize ih (by omega)
      have step := congrArg (fun u : ℕ => u.testBit (d*k+d)) hs
      simp only [Nat.testBit_or,Nat.testBit_and,ones_bit hn,Nat.testBit_shiftLeft,
        Nat.le_add_left,decide_true,Nat.add_sub_cancel,ih] at step
      simpa using step.symm
  · exact ones_bit hn

lemma bad_bit {n d k : ℕ} (hn : n < cap) (hd : d ∣ n) (hl : 2 ≤ d) (hu : d ≤ k+1)
    (h2 : 2*d ≤ n) : (bad k).testBit n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bad, Nat.testBit_or,Bool.or_eq_true]
    by_cases h : d ≤ k+1
    · exact Or.inl (ih h)
    have deq : d = k+2 := by omega
    subst d
    right
    rw [Nat.testBit_shiftLeft]
    have hh := Nat.dvd_sub hd (dvd_mul_left (k+2) 2)
    simp [h2,runMask_bit (by omega : n-2*(k+2)<cap) hh]

theorem prime_of_bit {n : ℕ} (hn : n < cap) (hn' : 2 ≤ n) (h : primes.testBit n = true) :
    Nat.Prime n := by
  by_contra np
  let d := n.minFac
  have hd : d ∣ n := Nat.minFac_dvd n
  have hl : 2 ≤ d := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hsq : d*d ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp
    (Nat.minFac_le_div (by omega) np)
  have hu : d ≤ 723+1 := by
    by_contra! hbig
    have := Nat.mul_le_mul (by omega : 725 ≤ d) (by omega : 725 ≤ d)
    unfold cap at hn
    omega
  have h2 := (Nat.mul_le_mul_right d hl).trans hsq
  simp [primes,Nat.testBit_xor,Nat.testBit_and,ones_bit hn,bad_bit hn hd hl hu h2] at h



lemma bit_prime {n : ℕ} (hn : n < cap) (h : primes.testBit n = true) : Nat.Prime n := by
  apply prime_of_bit hn _ h
  by_contra! hsmall
  have hb : ∀ k, (bad k).testBit n = true := by
    intro k
    induction k with
    | zero =>
      have : n ≤ 1 := by omega
      interval_cases n <;> decide
    | succ k ih => simp [bad,Nat.testBit_or,ih]
  simp [primes,Nat.testBit_xor,Nat.testBit_and,ones_bit hn,hb] at h

lemma covers_sound {xs : List ℕ} {n : ℕ} (hn : n < cap)
    (h : (covers xs).testBit n = true) :
    ∃ p ∈ xs, p < n ∧ Nat.Prime p ∧ Nat.Prime (n-p) := by
  induction xs with
  | nil => simp [covers] at h
  | cons p xs ih =>
    rw [covers,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hp|ht
    · split at hp
      · rename_i hpr
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hp
        have hprime := bit_prime (by omega : n-p < cap) hp.2
        have := hprime.two_le
        exact ⟨p,List.mem_cons_self,by omega,bit_prime (by omega) hpr,hprime⟩
      · simp at hp
    · obtain ⟨q,hq,hw⟩ := ih ht
      exact ⟨q,List.mem_cons_of_mem _ hq,hw⟩

lemma cover_witness {lo hi n : ℕ} {xs : List ℕ}
    (ht : covers xs &&& target lo hi = target lo hi)
    (hc : hi ≤ cap) (hl : lo ≤ n) (hu : n < hi) (he : Even n) :
    ∃ p ∈ xs, p < n ∧ Nat.Prime p ∧ Nat.Prime (n-p) := by
  have hn : n < cap := lt_of_lt_of_le hu hc
  have hb : (target lo hi).testBit n = true := by
    simp [target,Nat.testBit_xor,Nat.one_shiftLeft,
      hu,not_lt.mpr hl,runMask_bit hn (even_iff_two_dvd.mp he)]
  have heq := congrArg (fun z : ℕ => z.testBit n) ht
  simp only [Nat.testBit_and,hb,Bool.and_true] at heq
  exact covers_sound hn heq

theorem central_base (n : ℕ) (hl : 262144 ≤ n) (hu : n < 524288) (he : Even n) :
    ∃ p : ℕ, (p < n ∧ Nat.Prime p ∧ Nat.Prime (n-p)) ∧ (n ≤ 4*p ∧ 4*p ≤ 3*n) := by
  obtain ⟨p,hp,h⟩ := cover_witness cover_base (by decide) hl hu he
  have hlist : ∀ t ∈ centralList, 131072 ≤ t ∧ t ≤ 196608 := by decide +kernel
  have := hlist p hp
  exact ⟨p,h,by omega⟩

theorem goldbach_small (n : ℕ) (hl : 4 ≤ n) (hu : n < 262144) (he : Even n) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (n-p) := by
  obtain ⟨p,_,h⟩ := cover_witness cover_small (by decide) hl hu he
  exact ⟨p,h⟩

end Barycenter

namespace Barycenter

theorem central_of_claim (h : Claim) :
    ∀ n : ℕ, 262144 ≤ n → Even n → Central n :=
  descent h central_base

theorem goldbach_of_claim (h : Claim) (n : ℕ) (hl : 4 ≤ n) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  have hp : ∃ p : ℕ, Pair n p := by
    by_cases small : n < 262144
    · exact goldbach_small n hl small he
    obtain ⟨p,hp,_⟩ := central_of_claim h n (by omega) he
    exact ⟨p,hp⟩
  obtain ⟨p,hp',hp,hq⟩ := hp
  exact ⟨p,n-p,hp,hq,by omega⟩


end Barycenter
#print axioms Barycenter.central_base
#print axioms Barycenter.goldbach_small
#print axioms Barycenter.central_of_claim
#print axioms Barycenter.goldbach_of_claim
