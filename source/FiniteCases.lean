-- Finite boundary and local checks. Adapted to the common definitions in TwoPrimes.
import TwoPrimes
namespace Barycenter.EndpointStudy

def Avoid (a b l x : ℕ) : Prop :=
  a % l ≠ x % l ∧ b % l ≠ x % l ∧ (a+x) % l ≠ 0 ∧ (b+x) % l ≠ 0

lemma avoidLarge (a b l : ℕ) (hl : 5 ≤ l) : ∃ x, Avoid a b l x := by
  let bad : Finset ℕ := {a % l, b % l, (l-a%l)%l, (l-b%l)%l}
  have bound : bad.card < (Finset.range l).card := by
    rw [Finset.card_range]
    unfold bad
    have h₁ := Finset.card_insert_le (a%l) ({b%l,(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
    have h₂ := Finset.card_insert_le (b%l) ({(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
    have h₃ := Finset.card_insert_le ((l-a%l)%l) ({(l-b%l)%l} : Finset ℕ)
    rw [Finset.card_singleton] at h₃
    omega
  obtain ⟨x,hx,good⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
  rw [Finset.mem_range] at hx
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at good
  have neg (c : ℕ) (hc : x ≠ (l-c%l)%l) : (c+x)%l ≠ 0 := by
    intro hz
    have h : c+x ≡ c+(l-c%l) [MOD l] := by
      have hh : c+(l-c%l) ≡ 0 [MOD l] := by
        have hle := Nat.mod_lt c (by omega : 0 < l)
        have h' := (Nat.mod_modEq c l).add (Nat.ModEq.refl (l-c%l))
        rw [Nat.add_sub_of_le hle.le] at h'
        exact h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
      exact (show c+x ≡ 0 [MOD l] from hz.trans (Nat.zero_mod _).symm).trans hh.symm
    have hh := Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) h
    exact hc ((Nat.mod_eq_of_lt hx).symm.trans hh)
  exact ⟨x, by rw [Nat.mod_eq_of_lt hx]; exact Ne.symm good.1,
    by rw [Nat.mod_eq_of_lt hx]; exact Ne.symm good.2.1,
    neg a good.2.2.1, neg b good.2.2.2⟩

lemma local_solution {a b l : ℕ} (h2 : a%2=b%2) (h3 : a%3=b%3)
    (hl : Nat.Prime l) : ∃ x, Avoid a b l x := by
  by_cases h : l = 2
  · subst l
    by_cases h' : a%2 = 0
    · exact ⟨1, by unfold Avoid; omega⟩
    · exact ⟨0, by unfold Avoid; omega⟩
  by_cases h' : l = 3
  · subst l
    by_cases h'' : a%3 = 0
    · exact ⟨1, by unfold Avoid; omega⟩
    · exact ⟨0, by unfold Avoid; omega⟩
  have := hl.two_le
  have hf : l ≠ 4 := by intro hf; subst l; norm_num at hl
  exact avoidLarge a b l (by omega)

lemma crt_offset {a b : ℕ} (h2 : a%2=b%2) (h3 : a%3=b%3)
    (S : Finset ℕ) (hs : ∀ l ∈ S, Nat.Prime l) :
    ∃ x : ℕ, (∏ l ∈ S, l) ≤ x ∧ x < 2*(∏ l ∈ S, l) ∧ ∀ l ∈ S, Avoid a b l x := by
  have loc : ∀ l : ℕ, ∃ x, l ∈ S → Avoid a b l x := by
    intro l
    by_cases h : l ∈ S
    · obtain ⟨x,hx⟩ := local_solution h2 h3 (hs l h)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose v hv using loc
  have nz : ∀ l ∈ S, id l ≠ 0 := fun l hl => (hs l hl).ne_zero
  have pp : Set.Pairwise (↑S : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun i hi j hj hij => (Nat.coprime_primes (hs i hi) (hs j hj)).mpr hij
  let y := Nat.chineseRemainderOfFinset v id S nz pp
  let w := ∏ l ∈ S, l
  have hy : (y : ℕ) < w := Nat.chineseRemainderOfFinset_lt_prod v id nz pp
  refine ⟨y.val+w, Nat.le_add_left _ _, by change y.val+w < 2*w; omega, ?_⟩
  intro l hl
  have hw : l ∣ w := Finset.dvd_prod_of_mem id hl
  have eq : y.val+w ≡ v l [MOD l] := by
    simpa using (show y.val ≡ v l [MOD l] from y.property l hl).add
      (Nat.modEq_zero_iff_dvd.mpr hw)
  have ha := (Nat.ModEq.refl a).add eq
  have hb := (Nat.ModEq.refl b).add eq
  unfold Nat.ModEq at ha hb eq
  unfold Avoid
  rw [ha,hb,eq]
  exact hv l hl

def Rough (S : Finset ℕ) (u : ℕ) : Prop := 1 < u ∧ ∀ l ∈ S, ¬ l ∣ u

lemma rough_sub {a x : ℕ} {S : Finset ℕ} (h : x+1 < a)
    (hx : ∀ l ∈ S, a%l ≠ x%l) : Rough S (a-x) := by
  refine ⟨by omega, ?_⟩
  intro l hl hd
  have eq := (Nat.modEq_zero_iff_dvd.mpr hd).add (Nat.ModEq.refl x)
  rw [Nat.sub_add_cancel (by omega),zero_add] at eq
  exact hx l hl eq

lemma rough_add {a x : ℕ} {S : Finset ℕ} (h : x+1 < a)
    (hx : ∀ l ∈ S, (a+x)%l ≠ 0) : Rough S (a+x) :=
  ⟨by omega, fun l hl hd => hx l hl (Nat.mod_eq_zero_of_dvd hd)⟩

def SievedChild (S : Finset ℕ) (n e p : ℕ) : Prop :=
  let m := 2*n+2*e
  ∃ q r : ℕ, q < m ∧ r < m ∧ q ≠ r ∧ Mid m q ∧ Nat.dist (q+r) (4*p+2*e) ≤ 2 ∧
    Rough S q ∧ Rough S (m-q) ∧ Rough S r ∧ Rough S (m-r)

theorem sieve {n e p : ℕ} (hn : 262144 ≤ n) (hm : Mid n p)
    (S : Finset ℕ) (hs : ∀ l ∈ S, Nat.Prime l) (hw : 4*(∏ l ∈ S, l)+4 ≤ n) :
    SievedChild S n e p := by
  unfold Mid at hm
  let m := 2*n+2*e
  let a := 2*p+e+1-((2*p+e+1+m)%3)
  let b := m-a
  have ha : 2*p+e ≤ a+1 ∧ a ≤ 2*p+e+1 := by unfold a; omega
  have hab : a+b=m := by unfold b m; omega
  have h2 : a%2=b%2 := by unfold m at hab; omega
  have h3 : a%3=b%3 := by unfold a at hab ⊢; omega
  obtain ⟨x,hx,hx',good⟩ := crt_offset h2 h3 S hs
  have hx0 : 0 < x := by omega
  have ha' : x+1 < a := by omega
  have hb' : x+1 < b := by unfold m at hab; omega
  have ap := rough_add (S := S) ha' (fun l hl => (good l hl).2.2.1)
  have bp := rough_add (S := S) hb' (fun l hl => (good l hl).2.2.2)
  have am := rough_sub (S := S) ha' (fun l hl => (good l hl).1)
  have bm := rough_sub (S := S) hb' (fun l hl => (good l hl).2.1)
  unfold m at hab
  have eqp : 2*n+2*e-(a+x) = b-x := by omega
  have eqm : 2*n+2*e-(a-x) = b+x := by omega
  by_cases hab' : a ≤ b
  · exact ⟨a+x,a-x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, ap, by rwa [eqp], am, by rwa [eqm]⟩
  · exact ⟨a-x,a+x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, am, by rwa [eqm], ap, by rwa [eqp]⟩

theorem sieve13 {n e p : ℕ} (hn : 262144 ≤ n) (hm : Mid n p) :
    SievedChild {2,3,5,7,11,13} n e p := by
  apply sieve hn hm
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro l (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · have eq : (∏ l ∈ ({2,3,5,7,11,13} : Finset ℕ), l) = 30030 := by decide
    omega

set_option maxHeartbeats 1500000 in
theorem edge :
    262144 ≤ (262250 : ℕ) ∧ Even (262250 : ℕ) ∧ Pair 262250 65563 ∧ Mid 262250 65563 ∧
    Child 262250 0 65563 ∧
    ¬ ∃ q r : ℕ, Pair 524500 q ∧ Pair 524500 r ∧ q ≠ r ∧ Mid 524500 q ∧
      Mid 524500 r ∧ Nat.dist (q+r) 262252 ≤ 6 := by
  refine ⟨by decide, Nat.even_iff.mpr (by decide), ?_, ?_, ?_, ?_⟩
  · norm_num [Pair]
  · unfold Mid; omega
  · refine ⟨131441,130817,?_,?_,by decide,?_,by decide⟩
    · norm_num [Pair]
    · norm_num [Pair]
    · unfold Mid; omega
  · rintro ⟨q,r,hq,_,_,hm,hm',hd⟩
    unfold Mid at hm hm'
    unfold Nat.dist at hd
    have low : 131125 ≤ q := by omega
    have high : q ≤ 131133 := by omega
    interval_cases q <;> norm_num [Pair] at hq



lemma mod3_pair {m q : ℕ} (h : Pair m q) (h₁ : q ≠ 3) (h₂ : m-q ≠ 3)
    (hm : m%3 ≠ 0) : (2*q)%3 = m%3 := by
  have hq : q%3 ≠ 0 := fun h0 => h₁ ((h.2.1.dvd_iff_eq (by decide : 3 ≠ 1)).mp
    (Nat.dvd_of_mod_eq_zero h0))
  have hr : (m-q)%3 ≠ 0 := fun h0 => h₂ ((h.2.2.dvd_iff_eq (by decide : 3 ≠ 1)).mp
    (Nat.dvd_of_mod_eq_zero h0))
  have := h.1
  have dis : q%3 = 1 ∨ q%3 = 2 := by omega
  rcases dis with h | h <;> omega

theorem mod3_screen {m q r : ℕ} (hm : 524288 ≤ m) (hq : Pair m q) (hr : Pair m r)
    (hc : Mid m q) :
    m%3 = 0 ∨ r = 3 ∨ m-r = 3 ∨ (q+r)%3 = m%3 := by
  unfold Mid at hc
  by_cases h : m%3 = 0
  · exact Or.inl h
  by_cases h' : r = 3
  · exact Or.inr (Or.inl h')
  by_cases h'' : m-r = 3
  · exact Or.inr (Or.inr (Or.inl h''))
  have hq' := mod3_pair hq (by omega) (by omega) h
  have hr' := mod3_pair hr h' h'' h
  omega




set_option maxHeartbeats 1500000 in
theorem need_two :
    262144 ≤ (262146 : ℕ) ∧ Even (262146 : ℕ) ∧ Pair 262146 65563 ∧ Mid 262146 65563 ∧
    Pair 524294 136573 ∧ Pair 524294 125683 ∧ (136573 : ℕ) ≠ 125683 ∧ Mid 524294 136573 ∧
    Nat.dist (136573+125683) (4*65563+2*1) = 2 ∧
    ∀ q r, Pair 524294 q → Pair 524294 r → Mid 524294 q →
      2 ≤ Nat.dist (q+r) (4*65563+2*1) := by
  refine ⟨by decide, Nat.even_iff.mpr (by decide), ?_, ?_, ?_, ?_, by decide, ?_, by decide, ?_⟩
  · norm_num [Pair]
  · unfold Mid; omega
  · norm_num [Pair]
  · norm_num [Pair]
  · unfold Mid; omega
  intro q r hq hr hc
  have he : Even (524294 : ℕ) := Nat.even_iff.mpr (by decide)
  have oq := pair_odd (by decide) he hq
  have or' := pair_odd (by decide) he hr
  rcases mod3_screen (by decide) hq hr hc with h|h|h|h
  · norm_num at h
  · subst r; norm_num [Pair] at hr
  · have eq : r = 524291 := by omega
    subst r; norm_num [Pair] at hr
  · unfold Nat.dist
    omega

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def cap : ℕ := 524300
def ones : ℕ := (1 <<< cap)-1
def runMask (d : ℕ) : ℕ :=
  let z := ((1 <<< ((cap/d+1)*d))-1)/((1 <<< d)-1)
  if z%2 = 1 ∧ z ||| ((z <<< d) &&& ones) = z then z else ones

def bad : ℕ → ℕ
  | 0 => 3
  | k+1 => bad k ||| (runMask (k+2) <<< (2*(k+2)))

def primes : ℕ := ones ^^^ (bad 723 &&& ones)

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

def qs0 : List ℕ := [143977, 150721, 138349, 139921, 134887, 139021, 139597, 133039, 131641, 164239, 136237, 139999, 164011, 144757, 147031, 138937, 144241, 142099, 166867, 134089, 136111, 137119, 136177, 155797, 146767, 144829, 162739, 144511, 148387, 137089, 149491, 145531, 158359, 171799, 156979, 164587, 134851, 150991, 154267, 131437, 147487, 155191, 141769, 162937, 157291, 134077, 150301, 131899, 165829, 132019, 156229, 151471, 132367, 135511, 154027, 135829, 138247, 150961, 147391, 146161, 160807, 176989, 133981, 136711, 145207, 132049, 166219, 142297]
def qs1 : List ℕ := [132953, 133073, 138041, 133499, 137597, 133241, 134471, 132137, 131939, 134291, 135329, 135353, 138797, 138239, 132257, 134591, 131441, 138251, 131771, 135017, 135899, 138053, 138197, 141221, 131129, 132893, 131321, 139439, 134333, 141371, 144839, 138629, 135467, 141863, 142061, 137153, 139883, 133337, 132911, 135389, 142049, 134777, 145661, 137117, 131213]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def revBad (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => revBad m k ||| (runMask (k+2) <<< (m%(k+2)))

def labels (m : ℕ) : ℕ :=
  (primes ^^^ (primes &&& revBad m 723)) &&& ((1 <<< (m-1))-1)

def spread (z : ℕ) : ℕ → ℕ
  | 0 => z
  | k+1 => spread z k ||| (z <<< (2*(k+1)))

def reach (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs =>
    (if (labels m).testBit q ∧ m ≤ 4*q ∧ 4*q ≤ 3*m then
      spread (labels m ^^^ (1 <<< q)) 6 <<< q else 0) ||| reach m qs

def needed (e : ℕ) : ℕ :=
  ((runMask 4 &&& ((1 <<< 524289)-1)) ^^^
    (runMask 4 &&& ((1 <<< 262144)-1))) <<< (2*e+6)

theorem low0 : reach 524288 qs0 &&& needed 0 = needed 0 := by decide +kernel
theorem low1 : reach 524290 qs1 &&& needed 1 = needed 1 := by decide +kernel

lemma revBad_bit {m n d k : ℕ} (hn : n < cap) (hle : n ≤ m)
    (hd : d ∣ m-n) (hl : 2 ≤ d) (hu : d ≤ k+1) :
    (revBad m k).testBit n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [revBad, Nat.testBit_or,Bool.or_eq_true]
    by_cases h : d ≤ k+1
    · exact Or.inl (ih h)
    have deq : d = k+2 := by omega
    subst d
    right
    rw [Nat.testBit_shiftLeft]
    have eq := (Nat.modEq_zero_iff_dvd.mpr hd).add (Nat.ModEq.refl n)
    rw [Nat.sub_add_cancel hle,zero_add] at eq
    change m%(k+2)=n%(k+2) at eq
    rw [eq]
    have hh : k+2 ∣ n - n%(k+2) := by
      exact ⟨n/(k+2),by have := Nat.mod_add_div n (k+2); omega⟩
    simp [Nat.mod_le,runMask_bit (by omega : n-n%(k+2)<cap) hh]

theorem labels_sound {m n : ℕ} (hm : m < cap) (h : (labels m).testBit n = true) :
    Pair m n := by
  rw [labels,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_xor,Nat.testBit_and] at h
  have ht := h.2
  have hb : primes.testBit n = true := by
    by_contra! h'
    simp [h'] at h
  refine ⟨by omega,bit_prime (by omega) hb,?_⟩
  by_contra np
  let d := (m-n).minFac
  have hd : d ∣ m-n := Nat.minFac_dvd _
  have hl : 2 ≤ d := (Nat.minFac_prime (by omega : m-n ≠ 1)).two_le
  have hsq : d*d ≤ m-n := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp
    (Nat.minFac_le_div (by omega) np)
  have hu : d ≤ 723+1 := by
    by_contra! hbig
    have := Nat.mul_le_mul (by omega : 725 ≤ d) (by omega : 725 ≤ d)
    unfold cap at hm
    omega
  have hbad := revBad_bit (by omega : n < cap) (by omega) hd hl hu
  simp [hb,hbad] at h

lemma spread_sound {k z n : ℕ} (h : (spread z k).testBit n = true) :
    ∃ r : ℕ, z.testBit r = true ∧ r ≤ n ∧ n ≤ r+2*k := by
  induction k with
  | zero => exact ⟨n,h,le_rfl,by omega⟩
  | succ k ih =>
    rw [spread, Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨hl,h⟩
    · obtain ⟨r,hr,h₁,h₂⟩ := ih h
      exact ⟨r,hr,h₁,by omega⟩
    · exact ⟨_,h,by omega,by omega⟩

lemma reach_sound {n p e : ℕ} {qs : List ℕ} (hm : 2*n+2*e < cap)
    (h : (reach (2*n+2*e) qs).testBit (4*p+2*e+6) = true) :
    Child n e p := by
  induction qs with
  | nil => simp [reach] at h
  | cons q qs ih =>
    rw [reach,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      · rename_i hq
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨r,hr,hl,hu⟩ := spread_sound h.2
        rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow] at hr
        have hne : q ≠ r := by
          intro eq
          subst r
          simp [hq.1] at hr
        simp [hne] at hr
        exact ⟨q,r,labels_sound hm hq.1,labels_sound hm hr,hne,hq.2,by unfold Nat.dist; omega⟩
      · simp at h
    · exact ih h

theorem endpoint_half {p e : ℕ} (he : e ≤ 1) (hl : 262144 ≤ 4*p)
    (hu : 2*p ≤ 262144) : Child 262144 e p := by
  have hs : ∃ qs, reach (2*262144+2*e) qs &&& needed e = needed e := by
    interval_cases e
    · exact ⟨qs0,low0⟩
    · exact ⟨qs1,low1⟩
  obtain ⟨qs,hs⟩ := hs
  have hb : (needed e).testBit (4*p+2*e+6) = true := by
    rw [needed,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [show 4*p+2*e+6-(2*e+6) = 4*p by omega,Nat.testBit_xor,
        Nat.testBit_and,Nat.testBit_and,Nat.one_shiftLeft,Nat.one_shiftLeft,
        Nat.testBit_two_pow_sub_one 524289 (4*p),Nat.testBit_two_pow_sub_one 262144 (4*p)]
    have hc : 4*p < cap := by unfold cap; omega
    simp [runMask_bit hc (dvd_mul_right 4 p),not_lt.mpr hl,show 4*p < 524289 by omega]
  have h := congrArg (fun z : ℕ => z.testBit (4*p+2*e+6)) hs
  simp only [Nat.testBit_and,hb,Bool.and_true] at h
  exact reach_sound (by unfold cap; omega) h

theorem endpoint {p e : ℕ} (he : e ≤ 1) (hm : Mid 262144 p) :
    Child 262144 e p := by
  by_cases hu : 2*p ≤ 262144
  · exact endpoint_half he hm.1 hu
  have hb := child_flip (Nat.sub_le 262144 p) (endpoint_half he (mid_flip hm).1 (by omega))
  unfold Mid at hm
  rwa [Nat.sub_sub_self (by omega : p ≤ 262144)] at hb

#print axioms edge
#print axioms need_two
#print axioms sieve
#print axioms sieve13
#print axioms mod3_screen
#print axioms endpoint
end Barycenter.EndpointStudy
