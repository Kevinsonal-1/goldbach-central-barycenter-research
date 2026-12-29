import Mathlib
import Window

/-! The one-third law and central rows in dyadic intervals.
The theorems quantitative_rows and one_third have DyadicUniformity as a premise.
The lower bound third_lower is unconditional.
See Window for the AnalyticNumberTheory-Lean credits and license.
The pointwise challenge remains open.
Local provenance is recorded at each section, relative to selection-1229. -/

-- barycenter-average/BaryParents.lean
namespace BaryAverage
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def labels (n : ℕ) := (range n).filter fun p => p.Prime ∧ (n-p).Prime
def mid (n p : ℕ) : Prop := n ≤ 4*p ∧ 4*p ≤ 3*n
def parents (n : ℕ) := (labels n).filter (mid n)
def child (n p e d : ℕ) : Prop :=
  let m := 2*n+2*e
  ∃ q ∈ labels m, ∃ r ∈ labels m, q ≠ r ∧ mid m q ∧ Nat.dist (q+r) (4*p+2*e) ≤ d
def choices (n p e d : ℕ) :=
  let m := 2*n+2*e
  ((labels m) ×ˢ (labels m)).filter fun qr =>
    qr.1 ≠ qr.2 ∧ mid m qr.1 ∧ Nat.dist (qr.1+qr.2) (4*p+2*e) ≤ d

theorem label_mem {n p : ℕ} : p ∈ labels n ↔ p < n ∧ p.Prime ∧ (n-p).Prime := by
  simp [labels]

theorem choice_iff {n p e d : ℕ} : 0 < (choices n p e d).card ↔ child n p e d := by
  rw [card_pos]
  unfold choices child
  dsimp only
  constructor
  · rintro ⟨⟨q,r⟩,h⟩
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨q,(mem_product.mp h1).1,r,(mem_product.mp h1).2,h2⟩
  · rintro ⟨q,hq,r,hr,h⟩
    exact ⟨(q,r),mem_filter.mpr ⟨mem_product.mpr ⟨hq,hr⟩,h⟩⟩

lemma no_small {n r : ℕ} (hn : n % 30 = 18) (hr : r ∈ labels (2*n+2)) :
    3 < r ∧ 3 < (2*n+2)-r := by
  obtain ⟨h1,h2,h3⟩ := label_mem.mp hr
  have h4 := h2.two_le
  have h5 := h3.two_le
  have a : r ≠ 2 := by
    intro hr'
    rcases (Nat.dvd_prime h3).mp (by omega : 2 ∣ 2*n+2-r) with h|h <;> omega
  have b : r ≠ 3 := by
    intro hr'
    rcases (Nat.dvd_prime h3).mp (by omega : 5 ∣ 2*n+2-r) with h|h <;> omega
  have c : 2*n+2-r ≠ 2 := by
    intro he
    rcases (Nat.dvd_prime h2).mp (by omega : 2 ∣ r) with h|h <;> omega
  have d : 2*n+2-r ≠ 3 := by
    intro he
    rcases (Nat.dvd_prime h2).mp (by omega : 5 ∣ r) with h|h <;> omega
  omega

lemma residue {n r : ℕ} (hn : n % 30 = 18) (hr : r ∈ labels (2*n+2)) :
    r % 3 = 1 ∧ r % 2 = 1 := by
  obtain ⟨a,b⟩ := no_small hn hr
  obtain ⟨_,hp,hq⟩ := label_mem.mp hr
  have h1 : ¬ 3 ∣ r := fun e => by rcases (Nat.dvd_prime hp).mp e with h|h <;> omega
  have h2 : ¬ 3 ∣ 2*n+2-r := fun e => by rcases (Nat.dvd_prime hq).mp e with h|h <;> omega
  have h3 : ¬ 2 ∣ r := fun e => by rcases (Nat.dvd_prime hp).mp e with h|h <;> omega
  omega

/-- On an entire residue class no central parent can have error less than two. -/
theorem no_exact {n p : ℕ} (hn : n % 30 = 18) (hp : p ∈ parents n) :
    ¬ child n p 1 1 := by
  obtain ⟨h,hmid⟩ := mem_filter.mp hp
  have pp := (label_mem.mp h).2.1
  have ha : ¬ 3 ∣ p := by
    intro h'
    unfold mid at hmid
    rcases (Nat.dvd_prime pp).mp h' with he|he <;> omega
  rintro ⟨q,hq,r,hr,_,_,hd⟩
  obtain ⟨a,b⟩ := residue hn hq
  obtain ⟨c,d⟩ := residue hn hr
  unfold Nat.dist at hd
  omega

#print axioms no_exact
end
end BaryAverage

-- barycenter-average/Offsets.lean
namespace BaryAverage
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- b and c are integer corrections on the two sides. -/
def shifts (p s e b c : ℕ) : Prop :=
  b+c=2*e ∧ (2*p+b)%3 ≠ 0 ∧ (2*s+c)%3 ≠ 0

theorem pick_shifts {p s e : ℕ} (hp : p % 3 ≠ 0) (hs : s % 3 ≠ 0) (he : e ≤ 1) :
    ∃ b ≤ 2, ∃ c ≤ 2, shifts p s e b c := by
  by_cases h : e=0
  · exact ⟨0,by decide,0,by decide,by unfold shifts;omega⟩
  by_cases ha : (2*p+1)%3 ≠ 0 ∧ (2*s+1)%3 ≠ 0
  · exact ⟨1,by decide,1,by decide,by unfold shifts;omega⟩
  by_cases hb : (2*p+2)%3 ≠ 0
  · exact ⟨2,by decide,0,by decide,by unfold shifts;omega⟩
  exact ⟨0,by decide,2,by decide,by unfold shifts;omega⟩

def spanX (X : ℕ) := Icc ((X+7)/8) (X/4)
def quad (p s b c x : ℕ) : Prop :=
    (2*p+b+x).Prime ∧ (2*p+b-x).Prime ∧ (2*s+c+x).Prime ∧ (2*s+c-x).Prime
def offsets (X p s b c : ℕ) := (spanX X).filter (quad p s b c)
def orient (p s b x : ℕ) :=
  if p ≤ s then (2*p+b+x,2*p+b-x) else (2*p+b-x,2*p+b+x)

theorem orient_inj (p s b : ℕ) : Function.Injective (orient p s b) := by
  intro x y h
  unfold orient at h
  split at h <;> simp at h <;> omega

lemma orient_ok {X n p s e b c x : ℕ} (hX : 32 ≤ X) (hn : 2*X ≤ n)
    (hps : n = p+s) (hp : mid n p) (he : e ≤ 1) (h : b+c=2*e)
    (hx : x ∈ offsets X p s b c) :
    orient p s b x ∈ choices n p e 2 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_Icc.mp h1
  unfold mid at hp
  have hf : (2*n+2*e)-(2*p+b+x) = 2*s+c-x := by omega
  have hg : (2*n+2*e)-(2*p+b-x) = 2*s+c+x := by omega
  have hl : 2*p+b+x ∈ labels (2*n+2*e) :=
    label_mem.mpr ⟨by omega,h2,by rw [hf];exact h5⟩
  have hr : 2*p+b-x ∈ labels (2*n+2*e) :=
    label_mem.mpr ⟨by omega,h3,by rw [hg];exact h4⟩
  unfold choices
  dsimp only
  rw [mem_filter,mem_product]
  unfold orient mid Nat.dist
  split
  · exact ⟨⟨hl,hr⟩,by dsimp; omega⟩
  · exact ⟨⟨hr,hl⟩,by dsimp; omega⟩

theorem count_choices {X n p s e b c : ℕ} (hX : 32 ≤ X) (hn : 2*X ≤ n)
    (hps : n = p+s) (hp : mid n p) (he : e ≤ 1) (h : b+c=2*e) :
    (offsets X p s b c).card ≤ (choices n p e 2).card :=
  card_le_card_of_injOn (orient p s b) (fun _ => orient_ok hX hn hps hp he h)
    (orient_inj p s b).injOn

#print axioms pick_shifts
#print axioms count_choices
end
end BaryAverage

-- barycenter-average/LocalPrime.lean
namespace BaryAverage.Local
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def weight (p : ℕ) (ν : ℝ) := ((p:ℝ)-ν)*(p:ℝ)^3/((p:ℝ)-1)^4
def adjustment (p : ℕ) := 1+40/(p:ℝ)^2
def width (p : ℕ) := 4*(p:ℝ)^3/((p:ℝ)-1)^4

theorem adj_pos (p : ℕ) : 0 < adjustment p := by
  unfold adjustment
  positivity

lemma weight_anti {p : ℕ} {x y : ℝ} (h : x ≤ y) : weight p y ≤ weight p x :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left h _) (by positivity)) (by positivity)

lemma weight_lower {p : ℕ} (hp : 5 ≤ p) :
    (adjustment p)⁻¹ ≤ weight p 4 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  rw [inv_le_iff_one_le_mul₀ (adj_pos _)]
  unfold adjustment weight
  field_simp
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr h) h0.le]

lemma small_prime {p : ℕ} {ν : ℕ} (hp : Nat.Prime p) (hν : ν < p) (hu : ν ≤ 4) :
    (adjustment p)⁻¹ ≤ weight p ν := by
  by_cases h : 5 ≤ p
  · exact (weight_lower h).trans (weight_anti (by exact_mod_cast hu))
  have hg := hp.two_le
  have he : p ≠ 4 := by intro hh;rw [hh] at hp;norm_num at hp
  interval_cases p <;> interval_cases ν <;> norm_num [adjustment,weight] at *

lemma width_bound {p : ℕ} (h : 5 ≤ p) :
    width p ≤ 20/(p:ℝ)*weight p 4 := by
  have hp : (5:ℝ) ≤ p := by exact_mod_cast h
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  unfold width weight
  field_simp
  linarith

def forbidden (p b c u v : ℕ) : Finset ℕ :=
  {(2*u+b)%p,(p-(2*u+b)%p)%p,(2*v+c)%p,(p-(2*v+c)%p)%p}

def factor (p b c u v : ℕ) : ℝ := weight p (forbidden p b c u v).card

theorem four (p b c u v : ℕ) : (forbidden p b c u v).card ≤ 4 := by
  unfold forbidden
  exact card_le_four

theorem large_bounds (p : ℕ) (b c u v : ℕ) :
    weight p 4 ≤ factor p b c u v ∧ factor p b c u v ≤ weight p 0 := by
  exact ⟨weight_anti (by exact_mod_cast four p b c u v), weight_anti (by positivity)⟩

lemma width_eq (p : ℕ) : weight p 0 = weight p 4 + width p := by
  unfold weight width
  ring

#print axioms small_prime
#print axioms width_bound
end
end BaryAverage.Local

-- barycenter-average/LocalAverage.lean
namespace BaryAverage.Local
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {α : Type}

def avg (S : Finset α) (f : α → ℝ) (r : ℕ) : ℝ :=
  (∑ i ∈ S,(f i)^r)/(S.card:ℝ)

lemma mean_range {S : Finset α} {f : α → ℝ} {a b : ℝ} (hs : S.Nonempty)
    (h : ∀ i ∈ S, a ≤ f i ∧ f i ≤ b) :
    a ≤ avg S f 1 ∧ avg S f 1 ≤ b := by
  have hn : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  unfold avg
  simp only [pow_one]
  rw [le_div_iff₀ hn,div_le_iff₀ hn,mul_comm a,mul_comm b,
     ← nsmul_eq_mul,← nsmul_eq_mul,←sum_const,←sum_const]
  exact ⟨sum_le_sum fun i hi => (h i hi).1,sum_le_sum fun i hi => (h i hi).2⟩

lemma variance {S : Finset α} {f : α → ℝ} {a b : ℝ} (hs : S.Nonempty)
    (h : ∀ i ∈ S, a ≤ f i ∧ f i ≤ b) :
    avg S f 2 ≤ (avg S f 1)^2 + (b-a)^2 := by
  let m := avg S f 1
  have hn : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have h0 : m*(S.card:ℝ) = ∑ i ∈ S, f i := by
    unfold m avg
    simp only [pow_one,div_mul_cancel₀ _ hn.ne']
  obtain ⟨h1,h2⟩ := mean_range hs h
  have hh (i : α) (hi : i ∈ S) : (f i)^2 ≤ (b-a)^2 + 2*m*f i - m^2 := by
    obtain ⟨h3,h4⟩ := h i hi
    have he : |f i-m| ≤ b-a := abs_le.mpr
      ⟨by unfold m;linarith,by unfold m;linarith⟩
    nlinarith only [sq_abs (f i-m),pow_le_pow_left₀ (abs_nonneg _) he 2]
  have he := sum_le_sum hh
  rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ←mul_sum,←h0] at he
  change (∑ i ∈ S, (f i)^2)/(S.card:ℝ) ≤ m^2+(b-a)^2
  rw [div_le_iff₀ hn]
  linarith only [he]

def points (p : ℕ) := (Icc 1 (p-1)) ×ˢ (Icc 1 (p-1))
def sample (p b c : ℕ) (a : ℕ × ℕ) := factor p b c a.1 a.2
def average (p b c r : ℕ) := avg (points p) (sample p b c) r

lemma points_pos {p : ℕ} (h : 5 ≤ p) : (points p).Nonempty :=
  ⟨(1,1),mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩⟩

theorem average_lower {p : ℕ} (h : 5 ≤ p) (b c : ℕ) :
    (adjustment p)⁻¹ ≤ average p b c 1 := by
  refine (weight_lower h).trans ?_
  exact (mean_range (f:=sample p b c) (points_pos h)
    (fun i _ => large_bounds p b c i.1 i.2)).1

theorem average_second {p : ℕ} (h : 5 ≤ p) (b c : ℕ) :
    average p b c 2 ≤ (1+400/(p:ℝ)^2)*(average p b c 1)^2 := by
  have hh := variance (f:=sample p b c) (points_pos h)
    (fun i _ => large_bounds p b c i.1 i.2)
  rw [width_eq,add_sub_cancel_left] at hh
  have he : weight p 4 ≤ average p b c 1 :=
    (mean_range (f:=sample p b c) (points_pos h)
      (fun i _ => large_bounds p b c i.1 i.2)).1
  have h0 : 0 ≤ width p := by unfold width;positivity
  have hw := (width_bound h).trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply hh.trans
  change (average p b c 1)^2 + (width p)^2 ≤ _
  have ht := pow_le_pow_left₀ h0 hw 2
  rw [mul_pow,div_pow] at ht
  linarith only [ht]

#print axioms average_lower
#print axioms average_second
end
end BaryAverage.Local

-- barycenter-average/PrimeTail.lean
namespace BaryAverage.Local
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

lemma telescoping {w k : ℕ} (hw : 1 ≤ w) (hk : w ≤ k) :
    (∑ i ∈ Ioc w k, 1/(i:ℝ)^2) ≤ 1/(w:ℝ)-1/(k:ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have he : 1/((k:ℝ)+1)^2 ≤ 1/(k:ℝ)-1/((k:ℝ)+1) := by
      field_simp
      linarith
    have hu : Ioc w (k+1) = insert (k+1) (Ioc w k) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hu,sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    linarith only [he,ih]

lemma invsq {S : Finset ℕ} {w : ℕ} (hw : 1 ≤ w) (hs : ∀ p ∈ S, w < p) :
    (∑ p ∈ S, 1/(p:ℝ)^2) ≤ 1/(w:ℝ) := by
  let k := max w (S.sup id)
  have h1 : w ≤ k := le_max_left _ _
  have h2 : S ⊆ Ioc w k := by
    intro i hi
    exact mem_Ioc.mpr ⟨hs i hi,le_trans (le_sup (f:=id) hi) (le_max_right _ _)⟩
  refine (sum_le_sum_of_subset_of_nonneg h2 (fun _ _ _ => by positivity)).trans ?_
  exact (telescoping hw h1).trans (sub_le_self _ (by positivity))

lemma prod_bounded {S : Finset ℕ} {w : ℕ} (hw : 1 ≤ w) (hs : ∀ p ∈ S, w < p)
    (r : ℝ) (hr : 0 ≤ r) :
    (∏ p ∈ S, (1+r/(p:ℝ)^2)) ≤ exp (r/w) := by
  apply (prod_one_add_le_exp_sum S (f:=fun p => r/(p:ℝ)^2) (fun _ => by positivity)).trans
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (invsq hw hs) hr
  simpa only [mul_sum,←mul_div_assoc,mul_one] using h

theorem lower_product {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    {f : ℕ → ℝ} (hf : ∀ p ∈ S, (adjustment p)⁻¹ ≤ f p) :
    exp (-40) ≤ ∏ p ∈ S, f p := by
  refine le_trans (b := ∏ p ∈ S, (adjustment p)⁻¹) ?_
    (Finset.prod_le_prod₀ (fun p _ => (inv_pos.mpr (adj_pos p)).le) hf)
  rw [prod_inv_distrib,exp_neg]
  apply (inv_le_inv₀ (exp_pos _) (prod_pos fun i _ => adj_pos i)).mpr
  simpa only [Nat.cast_one,div_one,adjustment] using
    prod_bounded (w:=1) le_rfl (fun p hp => (hs p hp).one_lt) 40 (by norm_num)

lemma large_cut {δ : ℝ} (hd : 0 < δ) :
    ∃ w : ℕ, 7 ≤ w ∧ exp (400/w) < 1+δ := by
  have h := (tendsto_const_nhds (x:=(400:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := (Real.continuous_exp.tendsto _).comp h
  exact ((eventually_ge_atTop 7).and (he.eventually
    (gt_mem_nhds (by simpa using hd : exp 0 < 1+δ)))).exists

#print axioms lower_product
#print axioms large_cut
end
end BaryAverage.Local

-- barycenter-gowers/FirstCS.lean
namespace Barycenter.Uniform
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalised real third Gowers moment. -/
def diff (f : G → ℝ) (u a : G) : ℝ := f a * f (a+u)
def box4 (f : G → ℝ) (u v a : G) : ℝ := diff (diff f u) v a
def cube (f : G → ℝ) : ℝ :=
  ∑ u : G, ∑ v : G, ∑ z : G, ∑ w : G, box4 f u v z * box4 f u v (z+w)

def cap (f : G → ℝ) (L : ℝ) : Prop := ∀ a : G, |f a| ≤ L

omit [Fintype G] in
lemma cap.zero_le {f : G → ℝ} {L : ℝ} (h : cap f L) : 0 ≤ L :=
  (abs_nonneg _).trans (h 0)

omit [Fintype G] in
lemma cap.diffsq {f : G → ℝ} {L : ℝ} (h : cap f L) (u : G) :
    cap (diff f u) (L^2) := by
  intro x
  rw [diff,abs_mul,sq]
  exact mul_le_mul (h x) (h _) (abs_nonneg _) h.zero_le

lemma sum_translate (a : G) (h : G → ℝ) :
    (∑ x : G, h (a+x)) = ∑ x : G, h x :=
  Equiv.sum_comp (Equiv.addLeft a) h

lemma sum_translate' (a : G) (h : G → ℝ) :
    (∑ x : G, h (x+a)) = ∑ x : G, h x :=
  Equiv.sum_comp (Equiv.addRight a) h

lemma expand (f : G → ℝ) :
    (∑ a : G, f a)^2 = ∑ u : G, ∑ a : G, diff f u a := by
  rw [sum_comm,sq,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  unfold diff
  rw [←mul_sum,sum_translate]

lemma cs {ι : Type*} [Fintype ι] (A X : ι → ℝ) (L : ℝ) (h : ∀ i, |A i| ≤ L) :
    (∑ i, A i*X i)^2 ≤ (Fintype.card ι:ℝ)*L^2*(∑ i,(X i)^2) := by
  refine (sum_mul_sq_le_sq_mul_sq univ A X).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) _

def pair (f g j k : G → ℝ) : ℝ :=
  ∑ x : G, k x * ∑ a : G, j a * g (a-x) * f (a+x)

def stepOne (f g j : G → ℝ) : ℝ :=
  ∑ u : G, ∑ a : G, diff j u a * ∑ x : G, diff g u (a-x) * diff f u (a+x)

lemma first (f g j k : G → ℝ) {L : ℝ} (hk : cap k L) :
    pair f g j k ^ 2 ≤ (Fintype.card G:ℝ)*L^2*stepOne f g j := by
  refine (cs k (fun x => ∑ a : G, j a*g (a-x)*f (a+x)) L hk).trans ?_
  apply le_of_eq
  congr 1
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold diff
  dsimp only
  rw [show a+u-x=a-x+u by abel,add_right_comm a u x]
  ring

#print axioms first
end
end Barycenter.Uniform

-- barycenter-gowers/SecondCS.lean
namespace Barycenter.Uniform
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {G : Type*} [AddCommGroup G] [Fintype G]


def stepTwo (f g : G → ℝ) : ℝ :=
  ∑ u : G, ∑ v : G, ∑ d : G, box4 g u (-v) d * ∑ x : G, box4 f u v (d+x+x)

lemma second (f g j : G → ℝ) {L : ℝ} (hj : cap j L) :
    stepOne f g j ^ 2 ≤ (Fintype.card G:ℝ)^2*(L^2)^2*stepTwo f g := by
  let X := fun z : G × G => ∑ x : G, diff g z.1 (z.2-x) * diff f z.1 (z.2+x)
  have h := cs (fun z : G × G => diff j z.1 z.2) X (L^2) (fun z => hj.diffsq _ _)
  simp only [Fintype.sum_prod_type,Fintype.card_prod,←sq,Nat.cast_pow] at h
  refine h.trans ?_
  apply le_of_eq
  congr 1
  unfold stepTwo X
  simp_rw [expand]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun d x => box4 g u (-v) d * box4 f u v (d+x+x))]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_translate' x (fun a => diff (fun x => diff g u (a-x)*diff f u (a+x)) v x)]
  refine sum_congr rfl fun d _ => ?_
  unfold box4 diff
  simp only [add_sub_cancel_right,show d+x-(x+v)=d+ -v by abel,show d+x+(x+v)=d+x+x+v by abel]
  ring

lemma third (f g : G → ℝ) {L : ℝ} (hg : cap g L)
    (h2 : Function.Bijective (fun a : G => a+a)) :
    stepTwo f g ^ 2 ≤ (Fintype.card G:ℝ)^3*((L^2)^2)^2*((Fintype.card G:ℝ)*cube f) := by
  let X := fun z : G × G × G => ∑ x : G, box4 f z.1 z.2.1 (z.2.2+x+x)
  have h := cs (fun z : G × G × G => box4 g z.1 (-z.2.1) z.2.2) X ((L^2)^2)
    (fun z => (hg.diffsq _).diffsq _ _)
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,show
    (Fintype.card G:ℝ)*(Fintype.card G*(Fintype.card G:ℝ))=(Fintype.card G:ℝ)^3 by ring] at h
  refine h.trans ?_
  apply le_of_eq
  congr 1
  have e : ∀ (u v d : G), (∑ x : G, box4 f u v (d+x+x)) = ∑ z : G, box4 f u v z := by
    intro u v d
    simp_rw [add_assoc d]
    exact (Equiv.sum_comp (Equiv.ofBijective _ h2)
      (fun y => box4 f u v (d+y))).trans (sum_translate d (box4 f u v))
  unfold X cube
  simp_rw [e,expand,diff]
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  congr 1
  rw [sum_comm]

#print axioms second
#print axioms third
end
end Barycenter.Uniform

-- barycenter-gowers/PairBound.lean
namespace Barycenter.Uniform
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {G : Type*} [AddCommGroup G] [Fintype G]


def small (f : G → ℝ) (δ : ℝ) : Prop :=
  cube f ≤ δ^8 * (Fintype.card G:ℝ)^4

theorem pair_eight {g j k : G → ℝ} (f : G → ℝ) {P Q R : ℝ}
    (h2 : Function.Bijective (fun a : G => a+a)) (hg : cap g P) (hj : cap j Q) (hk : cap k R) :
    pair f g j k ^ 8 ≤ (Fintype.card G:ℝ)^12*(P*Q*R)^8*cube f := by
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (first f g j k hk) 2
  rw [mul_pow] at h1
  have h2' := h1.trans (mul_le_mul_of_nonneg_left (second f g j hj) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h2' 2
  rw [mul_pow,mul_pow _ (stepTwo f g)] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (third f g hg h2) (sq_nonneg _)) (sq_nonneg _))
  exact (by ring : pair f g j k^8 = ((pair f g j k^2)^2)^2).le.trans
    (h4.trans_eq (by ring))

theorem pair_bound {f g j k : G → ℝ} {P Q R δ : ℝ}
    (h2 : Function.Bijective (fun a : G => a+a)) (hd : 0 ≤ δ)
    (hf : small f δ) (hg : cap g P) (hj : cap j Q) (hk : cap k R) :
    |pair f g j k| ≤ δ*(P*Q*R)*(Fintype.card G:ℝ)^2 := by
  have hP := hg.zero_le
  have hQ := hj.zero_le
  have hR := hk.zero_le
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  rw [show |pair f g j k|^8 = pair f g j k^8 from (Even.pow_abs (by norm_num : Even (8:ℕ)) _)]
  refine (pair_eight f h2 hg hj hk).trans ?_
  exact (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (Fintype.card G:ℝ)^12*(P*Q*R)^8)).trans_eq
    (by ring)

theorem symmetry (f g j k : G → ℝ) :
    pair f g j k = pair g f j (fun x => k (-x)) := by
  rw [pair,pair,←Equiv.sum_comp (Equiv.neg G) (fun x => k x * ∑ a, j a * g (a-x) * f (a+x))]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.neg_apply]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [sub_neg_eq_add,←sub_eq_add_neg]
  ring

#print axioms pair_eight
#print axioms pair_bound
#print axioms symmetry
end
end Barycenter.Uniform

-- barycenter-gowers/TestForm.lean
namespace Barycenter.Uniform
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {G : Type*} [AddCommGroup G] [Fintype G]


def four (f g h i k : G → ℝ) (a b : G) :=
  ∑ x : G, k x * (f (a+x) * g (a-x)) * (h (b+x) * i (b-x))

def test (f g h i k : G → ℝ) (S : G → G → ℝ) :=
  ∑ a : G, ∑ b : G, S a b * four f g h i k a b

lemma test_flip (f g h i k : G → ℝ) (S : G → G → ℝ) :
    test f g h i k S = test h i f g k (fun b a => S a b) := by
  unfold test four
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  congr 1
  refine sum_congr rfl fun x _ => ?_
  ring

lemma test_sum (f g h i k : G → ℝ) (S : G → G → ℝ) :
    test f g h i k S =
      ∑ b : G, pair f g (fun a => S a b) (fun x => k x * (h (b+x) * i (b-x))) := by
  unfold test four pair
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  ring

lemma compare_pair {f g f' g' j k : G → ℝ} {L R δ : ℝ}
    (h2 : Function.Bijective (fun a : G => a+a)) (hd : 0 ≤ δ)
    (hf : small (f-f') δ) (hg : small (g-g') δ)
    (hf' : cap f' L) (hg' : cap g L) (hj : cap j 1) (hk : cap k R) :
    |pair f g j k - pair f' g' j k| ≤ 2*δ*(L*R)*(Fintype.card G:ℝ)^2 := by
  have ha : pair f g j k - pair f' g' j k =
      pair (f-f') g j k + pair f' (g-g') j k := by
    unfold pair
    rw [←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [←mul_sub,←mul_add,←sum_sub_distrib,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [ha,symmetry f' (g-g')]
  have hu : cap (fun x => k (-x)) R := fun _ => hk _
  exact (abs_add_le _ _).trans ((add_le_add (pair_bound h2 hd hf hg' hj hk)
    (pair_bound h2 hd hg hf' hj hu)).trans_eq (by ring))

lemma compare_two {f g f' g' h i k : G → ℝ} {S : G → G → ℝ} {L δ : ℝ}
    (h2 : Function.Bijective (fun a : G => a+a)) (hd : 0 ≤ δ)
    (hf : small (f-f') δ) (hg : small (g-g') δ)
    (hf' : cap f' L) (hg' : cap g L) (hh : cap h L) (hi : cap i L)
    (hk : cap k 1) (hs : ∀ a b, |S a b| ≤ 1) :
    |test f g h i k S - test f' g' h i k S| ≤ 2*δ*L^3*(Fintype.card G:ℝ)^3 := by
  rw [test_sum,test_sum,←sum_sub_distrib]
  have hbound (b : G) : cap (fun x => k x*(h (b+x)*i (b-x))) (L^2) := by
    intro x
    rw [abs_mul,abs_mul,sq]
    exact (mul_le_mul (hk _) (mul_le_mul (hh _) (hi _) (abs_nonneg _) hh.zero_le)
      (by positivity) (by norm_num)).trans_eq (one_mul _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum := sum_le_sum (s:=(univ:Finset G)) (fun b _ =>
    compare_pair h2 hd hf hg hf' hg' (j:=fun a => S a b) (fun a => hs a b) (hbound b))
  rw [sum_const,card_univ,nsmul_eq_mul] at hsum
  exact hsum.trans_eq (by ring)

#print axioms compare_two
end
end Barycenter.Uniform

-- barycenter-gowers/Discrepancy.lean
namespace Barycenter.Uniform
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {G : Type*} [AddCommGroup G] [Fintype G]


structure SquareData (G : Type*) where
  f : G → ℝ
  g : G → ℝ
  h : G → ℝ
  i : G → ℝ

def count (D : SquareData G) (k : G → ℝ) (a b : G) :=
  four D.f D.g D.h D.i k a b

def paired (D T : SquareData G) (L δ : ℝ) : Prop :=
  small (D.f - T.f) δ ∧ small (D.g - T.g) δ ∧
  small (D.h - T.h) δ ∧ small (D.i - T.i) δ ∧
  cap D.f L ∧ cap D.g L ∧ cap D.h L ∧ cap D.i L ∧
  cap T.f L ∧ cap T.g L ∧ cap T.h L ∧ cap T.i L

theorem two_axis {D T : SquareData G} {k : G → ℝ} {L δ : ℝ}
    (h2 : Function.Bijective (fun a : G => a+a)) (hd : 0 ≤ δ) (hs : paired D T L δ)
    (hk : cap k 1) {S : G → G → ℝ} (hj : ∀ a b, |S a b| ≤ 1) :
    |∑ a, ∑ b, S a b * (count D k a b - count T k a b)| ≤
      4*δ*L^3*(Fintype.card G:ℝ)^3 := by
  obtain ⟨hf,hg,hh,hi,_,hg',hh',hi',hf'',hg'',hh'',_⟩ := hs
  have hA := compare_two h2 hd hf hg hf'' hg' hh' hi' hk hj
  have hB := compare_two h2 hd hh hi hh'' hi' hf'' hg'' hk
    (S:=fun b a => S a b) (fun b a => hj a b)
  have hC : |test T.f T.g D.h D.i k S - test T.f T.g T.h T.i k S| ≤
      2*δ*L^3*(Fintype.card G:ℝ)^3 := by
    rw [test_flip T.f T.g D.h D.i,test_flip T.f T.g T.h T.i]
    exact hB
  simp only [mul_sub,sum_sub_distrib]
  change |test D.f D.g D.h D.i k S - test T.f T.g T.h T.i k S| ≤ _
  exact (abs_sub_le _ _ _).trans ((add_le_add hA hC).trans_eq (by ring))

theorem discrepancy {D T : SquareData G} {k : G → ℝ} {L δ : ℝ}
    (h2 : Function.Bijective (fun a : G => a+a)) (hd : 0 ≤ δ) (hs : paired D T L δ)
    (hk : cap k 1) :
    (∑ a, ∑ b, |count D k a b - count T k a b|) ≤
      4*δ*L^3*(Fintype.card G:ℝ)^3 := by
  let S := fun a b => if count T k a b ≤ count D k a b then (1:ℝ) else -1
  have hj : ∀ a b, |S a b| ≤ 1 := by intros; unfold S;split <;> norm_num
  have eq (a b : G) : S a b * (count D k a b - count T k a b) =
      |count D k a b - count T k a b| := by
    unfold S
    split
    next h => rw [one_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    next h => rw [neg_one_mul,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
  have h := two_axis h2 hd hs hk hj
  simp_rw [eq] at h
  exact (le_abs_self _).trans h

theorem rare {D T : SquareData G} {k : G → ℝ} {L δ γ : ℝ}
    (h2 : Function.Bijective (fun a : G => a+a)) (hd : 0 ≤ δ) (hs : paired D T L δ)
    (hk : cap k 1) (U : Finset (G × G))
    (hy : ∀ x ∈ U, 2*γ ≤ count T k x.1 x.2)
    (hu : ∀ x ∈ U, count D k x.1 x.2 ≤ γ) :
    (U.card:ℝ)*γ ≤ 4*δ*L^3*(Fintype.card G:ℝ)^3 := by
  let F := fun x : G × G => |count D k x.1 x.2 - count T k x.1 x.2|
  have h := discrepancy h2 hd hs hk
  have hu' : (∑ x, F x) ≤ 4*δ*L^3*(Fintype.card G:ℝ)^3 := by
    rw [Fintype.sum_prod_type]
    exact h
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans (sum_le_sum (g:=F) ?_)
    ((sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => abs_nonneg _)).trans hu')
  intro x hx
  exact le_trans (by linarith only [hy x hx,hu x hx]) (neg_le_abs _)

#print axioms two_axis
#print axioms discrepancy
#print axioms rare
end
end Barycenter.Uniform

-- barycenter-gowers/Spectrum.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


def admissible (m y : ℕ) := m%3 = 0 ∨ y%3 = m%3

/-- The ordered child pairs of exact sum y. -/
def fiber (m y : ℕ) :=
  ((labels m) ×ˢ (labels m)).filter fun z =>
    z.1 ≠ z.2 ∧ mid m z.1 ∧ z.1 + z.2 = y

lemma nonzero {p : ℕ} (hp : Nat.Prime p) (hne : p ≠ 3) : p%3 ≠ 0 := by
  intro h
  have hd := (Nat.dvd_prime hp).mp (show 3 ∣ p from Nat.dvd_of_mod_eq_zero h)
  omega

lemma non_small {m u : ℕ} (hu : u ∈ labels m) (h : u ≠ 3) (h' : m-u ≠ 3)
    (hm : m%3 ≠ 0) : (u+u)%3 = m%3 := by
  obtain ⟨h0,h1,h2⟩ := label_mem.mp hu
  have hi := nonzero h1 h
  have hj := nonzero h2 h'
  have hh : m%3 = (u%3+(m-u)%3)%3 := by rw [←Nat.add_mod];congr;omega
  rw [Nat.add_mod]
  rcases (show u%3=1 ∨ u%3=2 by omega) with h|h <;>
    rcases (show (m-u)%3=1 ∨ (m-u)%3=2 by omega) with h'|h' <;>
    rw [h,h'] at hh <;> rw [h] <;> omega

lemma forced {m y q r : ℕ} (hm : 20 ≤ m) (h : ¬admissible m y)
    (hx : (q,r) ∈ fiber m y) :
    (r=3 ∨ m-r=3) ∧ (m-3).Prime := by
  obtain ⟨hq',_,hc,he⟩ := mem_filter.mp hx
  obtain ⟨hq,hr⟩ := mem_product.mp hq'
  change mid m q at hc
  change q+r=y at he
  unfold mid at hc
  unfold admissible at h
  push Not at h
  have ha := non_small hq (by omega) (by omega) h.1
  obtain ⟨hr1,hr2,hr3⟩ := label_mem.mp hr
  by_cases hh : r=3
  · exact ⟨Or.inl hh,by rwa [hh] at hr3⟩
  by_cases hu : m-r=3
  · exact ⟨Or.inr hu,by rwa [show m-3=r by omega]⟩
  have hb := non_small hr hh hu h.1
  omega

theorem at_most_one {m y : ℕ} (hm : 20 ≤ m) (h : ¬admissible m y) :
    (fiber m y).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨q,r⟩ hu ⟨q',r'⟩ hv
  have h1 := (forced hm h hu).1
  have h2 := (forced hm h hv).1
  obtain ⟨_,_,ha,hq⟩ := mem_filter.mp hu
  obtain ⟨_,_,hb,hq'⟩ := mem_filter.mp hv
  simp only [mid,Prod.mk.injEq] at *
  omega

theorem forced_empty {m y : ℕ} (hm : 20 ≤ m) (h : ¬admissible m y)
    (hc : ¬ (m-3).Prime) : fiber m y = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨q,r⟩ hx
  exact hc (forced hm h hx).2

/-- Shift index j=0,...,6 corresponds to signed error 2j-6. -/
def center (p e j : ℕ) := 2*p+e+j-3
def total (p s e : ℕ) := 2*(p+s)+2*e
def legal (p s e j : ℕ) := (p+s+e)%3 = 0 ∨ (p+j)%3 = s%3

lemma exact_deviation {p e j : ℕ} (hp : 4 ≤ p) (hj : j ≤ 6) :
    Nat.dist (2*center p e j) (4*p+2*e) = Nat.dist (2*j) 6 := by
  unfold center Nat.dist
  omega

theorem legal_iff {p s e j : ℕ} (hp : 4 ≤ p) :
    legal p s e j ↔ admissible (total p s e) (2*center p e j) := by
  unfold legal admissible total center
  omega

theorem sharp_list {p s e j : ℕ} (hp : 4 ≤ p) (hs : 4 ≤ s)
    (hn : 10 ≤ p+s) (hj : j ≤ 6) (h : ¬ legal p s e j) :
    (fiber (total p s e) (2*center p e j)).card ≤ 1 ∧
    (¬(total p s e - 3).Prime → fiber (total p s e) (2*center p e j) = ∅) ∧
    Nat.dist (2*center p e j) (4*p+2*e) ≤ 6 ∧
    center p e j + center s e (6-j) = total p s e := by
  have hm : 20 ≤ total p s e := by unfold total;omega
  have hi := mt (legal_iff hp).mpr h
  refine ⟨at_most_one hm hi,forced_empty hm hi,?_,?_⟩
  · rw [exact_deviation hp hj]
    unfold Nat.dist;omega
  · unfold center total;omega

#print axioms at_most_one
#print axioms forced_empty
#print axioms sharp_list
end
end Barycenter.Spectrum

-- barycenter-gowers/ExactClass.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


lemma central_class {p s : ℕ} (hp : p.Prime) (hs : s.Prime) (hp' : 3 < p) (hs' : 3 < s) :
    legal p s 0 3 ∧ (legal p s 1 3 ↔ (p+s)%3 ≠ 0) ∧
    (∃ j ∈ Icc 2 4, legal p s 1 j) := by
  have h1 := nonzero hp (by omega)
  have h2 := nonzero hs (by omega)
  have he := (Nat.add_mod p s 3)
  unfold legal
  simp only [mem_Icc,add_zero]
  rcases (show p%3=1 ∨ p%3=2 by omega) with hx|hx <;>
    rcases (show s%3=1 ∨ s%3=2 by omega) with hy|hy <;>
    rw [hx,hy] at he <;> norm_num at he <;>
    refine ⟨by omega,by omega,?_⟩
  · exact ⟨3,by omega⟩
  · exact ⟨4,by omega⟩
  · exact ⟨2,by omega⟩
  · exact ⟨3,by omega⟩

theorem near_forced {n p : ℕ} (hn : 32 ≤ n) (hn' : n%3 = 0)
    (hp : p ∈ parents n) :
    choices n p 1 1 ⊆ fiber (2*n+2) (4*p+2) ∧
    (choices n p 1 1).card ≤ 1 ∧
    (¬(2*n-1).Prime → ¬child n p 1 1) := by
  obtain ⟨hp,hm⟩ := mem_filter.mp hp
  obtain ⟨hpn,hp,hs⟩ := label_mem.mp hp
  unfold mid at hm
  have h1 := nonzero hp (by omega)
  have hu : ¬admissible (2*n+2) (4*p+2) := by unfold admissible;omega
  have odd (q : ℕ) (hq : q ∈ labels (2*n+2)) : q%2=1 := by
    obtain ⟨hq',hq,hr⟩ := label_mem.mp hq
    by_cases h : q=2
    · have h' := hr.odd_of_ne_two (by omega)
      obtain ⟨t,ht⟩ := h'
      omega
    obtain ⟨t,ht⟩ := hq.odd_of_ne_two h
    omega
  have sub : choices n p 1 1 ⊆ fiber (2*n+2) (4*p+2) := by
    intro z hz
    obtain ⟨hz,hqr,hm,he⟩ := mem_filter.mp hz
    have ho1 := odd z.1 (mem_product.mp hz).1
    have ho2 := odd z.2 (mem_product.mp hz).2
    rw [fiber,mem_filter]
    refine ⟨hz,hqr,hm,?_⟩
    unfold Nat.dist at he
    omega
  refine ⟨sub,(card_le_card sub).trans (at_most_one (by omega) hu),?_⟩
  intro hc hh
  have h := card_le_card sub
  rw [forced_empty (by omega) hu (by rwa [show 2*n+2-3=2*n-1 by omega]),card_empty] at h
  exact (not_lt_of_ge h) (choice_iff.mpr hh)

theorem end_only {m y q r : ℕ} (hm : 20 ≤ m) (h : ¬admissible m y)
    (hx : (q,r) ∈ fiber m y) :
    4*y ≤ 3*m+12 ∨ 5*m ≤ 4*y+12 := by
  have h1 := (forced hm h hx).1
  obtain ⟨_,_,hc,he⟩ := mem_filter.mp hx
  change mid m q at hc
  change q+r=y at he
  unfold mid at hc
  omega

theorem inner_forbidden {n p : ℕ} (hn : 32 ≤ n) (hc : n%3 = 0)
    (hp : p.Prime) (hl : 3*n+5 < 8*p) (hu : 8*p+5 < 5*n) :
    fiber (2*n+2) (4*p+2) = ∅ := by
  have h1 := nonzero hp (by omega)
  have hi : ¬admissible (2*n+2) (4*p+2) := by unfold admissible;omega
  apply eq_empty_of_forall_notMem
  rintro ⟨q,r⟩ hx
  have he := end_only (by omega) hi hx
  omega

#print axioms central_class
#print axioms near_forced
#print axioms inner_forbidden
end
end Barycenter.Spectrum

-- barycenter-gowers/EndpointPair.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


lemma noncentral_endpoint {n p q r : ℕ} (hn : 32 ≤ n) (hp : p ∈ parents n)
    (h3 : n%3=0) (hx : (q,r) ∈ fiber (2*n+2) (4*p+2)) :
    (2*n-1).Prime ∧
    ((r=3 ∧ q=4*p-1 ∧ (4*p-1).Prime ∧ (2*n+3-4*p).Prime ∧ 8*p≤3*n+5) ∨
     (r=2*n-1 ∧ 2*n+2-q=4*(n-p)-1 ∧ (4*(n-p)-1).Prime ∧ (4*p+3-2*n).Prime ∧
       8*(n-p) ≤ 3*n+5)) := by
  obtain ⟨hs,hm⟩ := mem_filter.mp hp
  obtain ⟨h0,ha,_⟩ := label_mem.mp hs
  unfold mid at hm
  have h1 := nonzero ha (by omega)
  have hu : ¬ admissible (2*n+2) (4*p+2) := by unfold admissible;omega
  obtain ⟨hr,hpr⟩ := forced (by omega) hu hx
  obtain ⟨ht,_,hmid,hy⟩ := mem_filter.mp hx
  obtain ⟨_,hq,hq'⟩ := label_mem.mp (mem_product.mp ht).1
  change q.Prime at hq
  change (2*n+2-q).Prime at hq'
  change q+r=4*p+2 at hy
  change mid (2*n+2) q at hmid
  unfold mid at hmid
  rw [show 2*n+2-3=2*n-1 by omega] at hpr
  refine ⟨hpr,?_⟩
  rcases hr with hr|hr
  · refine Or.inl ⟨hr,by omega,?_,?_,by omega⟩
    · rwa [show 4*p-1=q by omega]
    · rwa [show 2*n+3-4*p=2*n+2-q by omega]
  · refine Or.inr ⟨by omega,by omega,?_,?_,by omega⟩
    · rwa [show 4*(n-p)-1=2*n+2-q by omega]
    · rwa [show 4*p+3-2*n=q by omega]

theorem endpoint_to_prime_pair {n p : ℕ} (hn : 32 ≤ n) (hp : p ∈ parents n)
    (h3 : n%3=0) (hx : child n p 1 1) :
    ∃ t : ℕ, n ≤ 4*t ∧ 8*t ≤ 3*n+5 ∧ Nat.Prime t ∧ Nat.Prime (4*t-1) := by
  have h := choice_iff.mpr hx
  obtain ⟨⟨q,r⟩,hz⟩ := card_pos.mp h
  have he := noncentral_endpoint hn hp h3 ((near_forced hn h3 hp).1 hz)
  obtain ⟨hl,hm⟩ := mem_filter.mp hp
  obtain ⟨hpn,hu,hv⟩ := label_mem.mp hl
  unfold mid at hm
  rcases he.2 with ha|ha
  · exact ⟨p,hm.1,ha.2.2.2.2,hu,ha.2.2.1⟩
  · exact ⟨n-p,by omega,ha.2.2.2.2,hv,ha.2.2.1⟩

theorem unbounded_obstruction
    (h : ∀ X : ℕ, ∃ n ≥ X, Even n ∧ n%3=0 ∧ ∃ p ∈ parents n, child n p 1 1) :
    ∀ K : ℕ, ∃ p ≥ K, p.Prime ∧ (4*p-1).Prime := by
  intro K
  obtain ⟨n,hn,_,h3,p,hp,hh⟩ := h (4*K+32)
  obtain ⟨t,ht,_,h1,h2⟩ := endpoint_to_prime_pair (by omega) hp h3 hh
  exact ⟨t,by omega,h1,h2⟩

lemma sole {n p q r : ℕ} (hn : 32 ≤ n) (h3 : n%3=0) (hp : p ∈ parents n)
    (hi : (q,r) ∈ choices n p 1 1) : choices n p 1 1 = {(q,r)} := by
  symm
  refine eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) ?_
  rw [card_singleton]
  exact (near_forced hn h3 hp).2.1

def UniqueAt (n p q : ℕ) : Prop :=
  n ≥ 262144 ∧ Even n ∧ n%3 = 0 ∧ p ∈ parents n ∧
    choices n p 1 1 = {(q,3)}

lemma make_unique (n p q : ℕ) (hn : 262144 ≤ n) (he : Even n) (h3 : n%3=0)
    (hm : mid n p) (hp : p.Prime) (hs : (n-p).Prime)
    (hq : q.Prime) (hq' : (2*n+2-q).Prime) (hr : (2*n-1).Prime)
    (hc : mid (2*n+2) q) (hd : q+3=4*p+2) : UniqueAt n p q := by
  have hpm : p ∈ parents n := mem_filter.mpr ⟨label_mem.mpr
    ⟨by unfold mid at hm;omega,hp,hs⟩,hm⟩
  refine ⟨hn,he,h3,hpm,sole (by omega) h3 hpm ?_⟩
  unfold choices
  dsimp only
  rw [mem_filter,mem_product,label_mem,label_mem]
  simp only [mul_one]
  unfold mid Nat.dist at *
  exact ⟨⟨⟨by omega,hq,hq'⟩,by omega,by decide,by rwa [show 2*n+2-3=2*n-1 by omega]⟩,
    by omega,hc,by omega⟩

set_option maxRecDepth 4096 in
theorem exact_singleton : UniqueAt 262176 67733 270931 := by
  apply make_unique <;> norm_num [mid,Nat.even_iff]

#print axioms noncentral_endpoint
#print axioms unbounded_obstruction
#print axioms exact_singleton
end
end Barycenter.Spectrum

-- barycenter-gowers/BoxSiftingCore.lean
-- From the parallel central barycenter proof, FullSieve.lean, BoxSifting portion.
namespace Barycenter.BoxSifting
open Finset
set_option maxHeartbeats 1300000

def Pool (N d r : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range N).filter (fun x => x ≡ r [MOD d] ∧ ∀ l ∈ S, x%l ∉ B l)

def join (d l r b : ℕ) (co : d.Coprime l) : ℕ :=
  (Nat.chineseRemainder co r b).val

lemma subpool {N d r l b : ℕ} (co : d.Coprime l) (hb : b < l)
    (B : ℕ → Finset ℕ) (S : Finset ℕ) :
    (Pool N d r B S).filter (fun x => x%l = b) =
      Pool N (d*l) (join d l r b co) B S := by
  ext x
  have hd : join d l r b co ≡ r [MOD d] := (Nat.chineseRemainder co r b).property.1
  have hl : join d l r b co ≡ b [MOD l] := (Nat.chineseRemainder co r b).property.2
  simp only [Pool,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul co]
  have hl' : join d l r b co % l = b := Eq.trans hl (Nat.mod_eq_of_lt hb)
  unfold Nat.ModEq at hd ⊢
  rw [hd,hl']
  tauto

lemma split_pool (N d r l : ℕ) (co : d.Coprime l) (B : ℕ → Finset ℕ)
    (hb : ∀ b ∈ B l, b < l) (S : Finset ℕ) :
    (Pool N d r B (insert l S)).card +
      ∑ b ∈ B l, (Pool N (d*l) (join d l r b co) B S).card = (Pool N d r B S).card := by
  have eq : Pool N d r B (insert l S) =
      (Pool N d r B S).filter (fun x => x%l ∉ B l) := by
    ext x
    simp only [Pool,mem_filter,forall_mem_insert]
    tauto
  rw [eq,add_comm]
  have ef : (∑ b ∈ B l, (Pool N (d*l) (join d l r b co) B S).card) =
      ((Pool N d r B S).filter (fun x => x%l ∈ B l)).card := by
    rw [← sum_card_fiberwise_eq_card_filter _ (B l) (fun x => x%l)]
    exact sum_congr rfl fun b hb' => congrArg card (subpool co (hb b hb') B S).symm
  rw [ef]
  exact card_filter_add_card_filter_not _

def mainTerm (N d : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ) : ℚ :=
  (N : ℚ)/d * ∏ l ∈ S, (1 - ((B l).card : ℚ)/l)

def budget (B : ℕ → Finset ℕ) (S : Finset ℕ) : ℚ :=
  ∏ l ∈ S, (1 + ((B l).card : ℚ))

lemma base_error (N d r : ℕ) (hd : 0 < d) (B : ℕ → Finset ℕ) :
    |((Pool N d r B ∅).card : ℚ) - (N : ℚ)/d| ≤ 1 := by
  have eq : Pool N d r B ∅ = (range N).filter (fun x => x ≡ r [MOD d]) := by
    ext; simp [Pool]
  rw [eq,← Nat.count_eq_card_filter_range,Nat.count_modEq_card N hd r]
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h₁ : ((N/d : ℕ) : ℚ) ≤ (N : ℚ)/d := by
    rw [le_div_iff₀ hd',mul_comm]
    exact_mod_cast Nat.mul_div_le N d
  have h₂ : (N : ℚ)/d < ((N/d : ℕ) : ℚ)+1 := by
    rw [div_lt_iff₀ hd',mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ N hd
  rw [abs_le]
  split <;> push_cast <;> constructor <;> linarith


end Barycenter.BoxSifting
namespace Barycenter.BoxSifting
open Finset
set_option maxHeartbeats 1500000
abbrev err (B : ℕ → Finset ℕ) (S : Finset ℕ) (N d r : ℕ) : ℚ :=
  ((Pool N d r B S).card : ℚ) - mainTerm N d B S

def Ok (B : ℕ → Finset ℕ) (S : Finset ℕ) : Prop :=
  ∀ l ∈ S, Nat.Prime l ∧ (∀ b ∈ B l, b < l) ∧ (B l).card < l

def Controlled (B : ℕ → Finset ℕ) (S : Finset ℕ) (C L : ℕ) : Prop :=
  ∀ k N d r : ℕ, 0 < d → (∀ l ∈ S, d.Coprime l) → d*C*L^k ≤ N →
  (4:ℚ)^k ≤ mainTerm N d B S ∧ (4:ℚ)^k * |err B S N d r| ≤ mainTerm N d B S

lemma control_empty (B : ℕ → Finset ℕ) : Controlled B ∅ 1 4 := by
  intro k N d r hd _ hN
  have h : (4:ℚ)^k ≤ (N:ℚ)/d := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℚ) < d),mul_comm]
    exact_mod_cast (show d*4^k ≤ N by simpa using hN)
  simp only [mainTerm,prod_empty,mul_one,err]
  refine ⟨h,?_⟩
  exact (mul_le_of_le_one_right (by positivity) (base_error N d r hd B)).trans h

lemma control_mono {B : ℕ → Finset ℕ} {S : Finset ℕ} {C L C' L' : ℕ}
    (h : Controlled B S C L) (hC : C ≤ C') (hL : L ≤ L') : Controlled B S C' L' := by
  intro k N d r hd co hn
  apply h k N d r hd co
  exact le_trans (by gcongr) hn



end Barycenter.BoxSifting
namespace Barycenter.BoxSifting
open Finset Real
set_option maxHeartbeats 1500000

lemma log_progress {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b-a)/(b*log b) ≤ log (log b) - log (log a) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hla := log_pos ha
  have hlb := log_pos (ha.trans_le hab)
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hla hlb)
  rw [Real.log_div ha'.ne' hb'.ne'] at h₁
  rw [Real.log_div hla.ne' hlb.ne'] at h₂
  rw [show (b-a)/(b*log b)=(b-a)/b/log b by ring]
  have h₃ : (b-a)/b ≤ log b-log a := by
    rw [sub_div,div_self hb'.ne']
    linarith
  apply (div_le_div_of_nonneg_right h₃ hlb.le).trans
  rw [sub_div,div_self hlb.ne']
  linarith

noncomputable def allowance (a b mass : ℝ) : ℝ :=
  log 4 * (1/log a + log (log b) - log (log a)) +
    (mass-log 4*b)/(b*log b)

lemma advance {a b c mass : ℝ} (hb : 1 < b) (hbc : b ≤ c) (hm : mass ≤ log 4*b) :
    allowance a b mass ≤ allowance a c mass := by
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have hlb := log_pos hb
  have hl := Real.log_le_log hb' hbc
  have h₁ : (mass-log 4*b)/(b*log b) ≤ (mass-log 4*b)/(c*log c) := by
    rw [div_le_div_iff₀ (by positivity) (by have := log_pos (hb.trans_le hbc); positivity)]
    exact mul_le_mul_of_nonpos_left (mul_le_mul hbc hl hlb.le hc'.le) (sub_nonpos.mpr hm)
  have h₂ := mul_le_mul_of_nonneg_left (log_progress hb hbc) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  unfold allowance
  rw [← mul_div_assoc] at h₂
  rw [show (mass-log 4*c)/(c*log c) =
    (mass-log 4*b)/(c*log c) - log 4*(c-b)/(c*log c) by ring]
  linarith

lemma theta_bound (T : Finset ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, log (l:ℝ) ≤ log 4*b := by
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x hb)
  rw [Chebyshev.theta_eq_sum_primesLE]
  apply sum_le_sum_of_subset_of_nonneg
  · intro l hl
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hu l hl),hs l hl⟩
  · intro l hl _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hl).2.one_lt.le)

lemma abel (T : Finset ℕ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hl : ∀ l ∈ T, a ≤ (l:ℝ)) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, (1:ℝ)/l ≤ allowance a b (∑ l ∈ T, log (l:ℝ)) := by
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [sum_empty]
    refine le_trans ?_ (advance ha hab (show 0 ≤ log 4*a from
      mul_nonneg (log_nonneg (by norm_num)) (by linarith)))
    have := log_pos ha
    have : 0 < a := by linarith
    unfold allowance
    field_simp
    linarith
  | insert l T hlt ih =>
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    have h₁ := hl l (mem_insert_self _ _)
    have h₂ := hu l (mem_insert_self _ _)
    have h₃ := ha.trans_le h₁
    have h₄ : ∀ i ∈ insert l T, (i:ℝ) ≤ l := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact_mod_cast (hlt i h).le
    specialize ih h₁ (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hl i (mem_insert_of_mem hi)) (fun i hi => h₄ i (mem_insert_of_mem hi))
    refine le_trans ?_ (advance h₃ h₂ (theta_bound _ (by linarith) hs h₄))
    rw [sum_insert hn,sum_insert hn]
    have h₅ : 0 < (l:ℝ) := by linarith
    have h₆ := log_pos h₃
    refine le_trans (add_le_add_right ih _) ?_
    unfold allowance
    apply le_of_eq
    field_simp
    ring

lemma high_harmonic {N : ℕ} (hN : 64 < N) (T : Finset ℕ)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, N.sqrt < l) (hhi : ∀ l ∈ T, l ≤ N)
    (h64 : ∀ l ∈ T, 64 < l) :
    ∑ l ∈ T, (1:ℚ)/l ≤ 13/10 := by
  let a := max 64 (Real.sqrt N)
  have hn : (64:ℝ) < N := by exact_mod_cast hN
  have ha : 64 ≤ a := le_max_left _ _
  have ha' : 1 < a := by linarith
  have han : a ≤ N := max_le hn.le (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have ht := abel T ha' han hs (fun l h => max_le (by exact_mod_cast (h64 l h).le)
    (Real.sqrt_le_iff.mpr ⟨by positivity,by rw [sq]; exact_mod_cast (Nat.sqrt_lt.mp (hlo l h)).le⟩))
    (fun l h => by exact_mod_cast hhi l h)
  have hm := theta_bound T (show (0:ℝ) ≤ N by positivity) hs (fun l h => by exact_mod_cast hhi l h)
  have he : log (log (N:ℝ)) - log (log a) ≤ log 2 := by
    have h₁ : (N:ℝ) ≤ a^2 := by
      have hh : Real.sqrt N ≤ a := le_max_right _ _
      exact (Real.sqrt_le_iff.mp hh).2
    have h₂ := Real.log_le_log (by linarith) h₁
    rw [Real.log_pow] at h₂
    norm_num at h₂
    have hal := Real.log_pos ha'
    have h₃ := Real.log_le_log (log_pos (by linarith : 1 < (N:ℝ))) h₂
    rw [Real.log_mul (by norm_num) hal.ne'] at h₃
    linarith
  have hlg : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h₀ : (0:ℝ) < log a := log_pos ha'
  have hu : log 4*(1/log a) ≤ 1/3 := by
    have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<4^3) (by norm_num; exact ha : (4:ℝ)^3 ≤ a)
    rw [Real.log_pow] at h₁
    rw [← mul_div_assoc,mul_one,div_le_iff₀ h₀]
    norm_num at h₁
    linarith
  have hln : 0 < log (N:ℝ) := log_pos (by linarith)
  have hneg := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm)
    (show (0:ℝ) ≤ N * log (N:ℝ) by positivity)
  have sq : log 4 * log 2 ≤ 29/30 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  unfold allowance at ht
  linarith [mul_le_mul_of_nonneg_left he hlg]

end Barycenter.BoxSifting

namespace Barycenter.BoxSifting
open Finset
set_option maxHeartbeats 1300000

lemma err_insert {B : ℕ → Finset ℕ} {S : Finset ℕ} {N d r l k : ℕ}
    (hl : l ∉ S) (co : d.Coprime l) (hb : ∀ b ∈ B l, b < l)
    (R : ℚ) (bound : ∀ b : ℕ, (4:ℚ)^k * |err B S N (d*l) (join d l r b co)| ≤ R) :
    (4:ℚ)^(k+1) * |err B (insert l S) N d r| ≤
    (4:ℚ)^(k+1) * |err B S N d r| + 4*((B l).card : ℚ)*R := by
  let e := fun b => err B S N (d*l) (join d l r b co)
  have diff : mainTerm N d B S - mainTerm N d B (insert l S) =
      ((B l).card : ℚ) * mainTerm N (d*l) B S := by
    unfold mainTerm
    rw [prod_insert hl]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have eq : err B (insert l S) N d r = err B S N d r - ∑ b ∈ B l, e b := by
    have step' := congrArg (Nat.cast : ℕ → ℚ) (split_pool N d r l co B hb S)
    push_cast at step'
    unfold e err
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← step']
    linarith
  have es : (4:ℚ)^k * |∑ b ∈ B l, e b| ≤ ((B l).card : ℚ) * R := by
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
    rw [Finset.mul_sum]
    simpa [e] using sum_le_sum (s:=B l) (fun b _ => bound b)
  rw [eq,pow_succ]
  have h := mul_le_mul_of_nonneg_left (abs_sub (err B S N d r) (∑ b ∈ B l, e b))
    (by positivity : 0 ≤ (4:ℚ)^k * 4)
  linarith

def amp (B : ℕ → Finset ℕ) (T : Finset ℕ) : ℚ :=
  ∏ l ∈ T, (1 + 4*((B l).card : ℚ)/l)
def dens (B : ℕ → Finset ℕ) (T : Finset ℕ) : ℚ :=
  ∏ l ∈ T, (1 - ((B l).card : ℚ)/l)

lemma amp_ge (B : ℕ → Finset ℕ) (T : Finset ℕ) : 1 ≤ amp B T := by
  unfold amp
  exact one_le_prod₀ (by intro i hi; exact le_add_of_nonneg_right (by positivity))

lemma dens_bounds {B : ℕ → Finset ℕ} {T : Finset ℕ} (ok : Ok B T) :
    0 ≤ dens B T ∧ dens B T ≤ 1 := by
  have h (l : ℕ) (hl : l ∈ T) : 0 ≤ 1 - ((B l).card : ℚ)/l := by
    have hp := ok l hl
    rw [sub_nonneg,div_le_iff₀ (by exact_mod_cast hp.1.pos : (0:ℚ)<l),one_mul]
    exact_mod_cast hp.2.2.le
  exact ⟨prod_nonneg h,prod_le_one₀ h (by intro i hi; exact sub_le_self _ (by positivity))⟩

lemma fast_error {B : ℕ → Finset ℕ} {S T : Finset ℕ} {C L W : ℕ}
    (ctrl : Controlled B S C L) (ok : Ok B (S ∪ T)) (dis : Disjoint S T)
    (w : 0 < W) (large : 1 ≤ L) (bound : ∀ l ∈ T, l ≤ W)
    (N d r k : ℕ) (hd : 0 < d) (co : ∀ l ∈ S ∪ T, d.Coprime l)
    (hn : d*C*(L*W)^k ≤ N) :
    (4:ℚ)^k * |err B (S ∪ T) N d r| ≤ 2*mainTerm N d B S * amp B T := by
  induction T using Finset.induction_on generalizing k d r with
  | empty =>
    simp only [union_empty] at *
    have ln : L ≤ L*W := by simpa using Nat.mul_le_mul_left L (show 1 ≤ W from w)
    have h := ctrl k N d r hd co (le_trans (by gcongr) hn)
    simp only [amp,prod_empty,mul_one]
    linarith [abs_nonneg (err B S N d r),show 0 ≤ (4:ℚ)^k by positivity]
  | @insert l T hl ih =>
    have sub : S ∪ T ⊆ S ∪ insert l T := union_subset_union (Subset.refl _) (subset_insert _ _)
    have hp := ok l (mem_union_right _ (mem_insert_self _ _))
    have co' : ∀ i ∈ S ∪ T, d.Coprime i := fun i hi => co i (sub hi)
    have cp := co l (mem_union_right _ (mem_insert_self _ _))
    have nmem : l ∉ S ∪ T := by
      exact fun h => (mem_union.mp h).elim
        (fun hs => disjoint_left.mp dis hs (mem_insert_self _ _)) hl
    specialize ih (fun i hi => ok i (sub hi)) (Disjoint.mono_right (subset_insert _ _) dis)
      (fun i hi => bound i (mem_insert_of_mem hi))
    cases k with
    | zero =>
      have hc : ∀ i ∈ S, d.Coprime i := fun i hi => co i (mem_union_left _ hi)
      obtain ⟨hm,he⟩ := ctrl 0 N d r hd hc (by simpa using hn)
      have card : (Pool N d r B (S ∪ insert l T)).card ≤ (Pool N d r B S).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hx,hm,hf⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,hm,fun l hl => hf l (mem_union_left _ hl)⟩
      have hcard : ((Pool N d r B (S ∪ insert l T)).card : ℚ) ≤ (Pool N d r B S).card :=
        by exact_mod_cast card
      have hdens := dens_bounds (B:=B) (T:=insert l T) (fun i hi => ok i (mem_union_right _ hi))
      have main : mainTerm N d B (S ∪ insert l T) =
          mainTerm N d B S * dens B (insert l T) := by
        unfold mainTerm dens
        rw [prod_union dis,mul_assoc]
      simp only [pow_zero,one_mul,err] at he hm ⊢
      have h₀ : 0 ≤ mainTerm N d B S := by linarith
      have hlower : 0 ≤ mainTerm N d B (S ∪ insert l T) := main.symm ▸ mul_nonneg h₀ hdens.1
      have hupper : mainTerm N d B (S ∪ insert l T) ≤ mainTerm N d B S := by
        rw [main]; exact mul_le_of_le_one_right h₀ hdens.2
      have hge := le_mul_of_one_le_right (show 0 ≤ 2 * mainTerm N d B S by linarith)
        (amp_ge B (insert l T))
      rw [abs_le]
      constructor
      · linarith [Nat.cast_nonneg (α:=ℚ) (Pool N d r B (S ∪ insert l T)).card]
      · linarith [(le_abs_self (((Pool N d r B S).card:ℚ)-mainTerm N d B S))]
    | succ k =>
      have co'' : ∀ i ∈ S ∪ T, (d*l).Coprime i := by
        intro i hi
        exact Nat.coprime_mul_iff_left.mpr ⟨co' i hi,
          (Nat.coprime_primes hp.1 (ok i (sub hi)).1).mpr (by rintro rfl; contradiction)⟩
      have hn' : d*l*C*(L*W)^k ≤ N := by
        have le : l ≤ L*W := (bound l (mem_insert_self _ _)).trans
          (by simpa using Nat.mul_le_mul_right W large)
        calc
          _ ≤ d*(L*W)*C*(L*W)^k := by gcongr
          _ = d*C*(L*W)^(k+1) := by ring
          _ ≤ N := hn
      have e₁ := ih d r (k+1) hd co' hn
      rw [union_insert]
      refine (err_insert (r:=r) (k:=k) (N:=N) nmem cp hp.2.1
        (2*mainTerm N (d*l) B S * amp B T)
        (fun b => ih (d*l) _ k (mul_pos hd hp.1.pos) co'' hn')).trans ?_
      apply le_trans (add_le_add_left e₁ _)
      unfold mainTerm amp
      rw [prod_insert hl]
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      exact le_of_eq (by ring)


lemma cost {B : ℕ → Finset ℕ} {T : Finset ℕ} {K : ℕ}
    (tiny : ∀ l ∈ T, ((B l).card : ℚ)/l ≤ 1/16)
    (weight : 15/2*(∑ l ∈ T, ((B l).card : ℚ)/l) + 1 ≤ 2*(K:ℚ)) :
    2 * amp B T ≤ 4^K * dens B T := by
  let f (i : ℕ) := ((B i).card : ℝ)/i
  have hf i : 0 ≤ f i := by unfold f; positivity
  have hs i (hi : i ∈ T) : f i ≤ 1/16 := by
    have := tiny i hi
    rw [← Rat.cast_le (K:=ℝ)] at this
    push_cast at this
    exact this
  have hstep (i : ℕ) (hi : i ∈ T) :
      1+4*f i ≤ Real.exp (5*f i) * (1-f i) := by
    have h := hs i hi
    have h₀ := hf i
    have e := Real.add_one_le_exp (5/2*f i)
    have h₂ : (1+5/2*f i)^2 ≤ Real.exp (5*f i) := by
      rw [show 5*f i = 5/2*f i + 5/2*f i by ring,Real.exp_add, sq, add_comm 1]
      exact mul_self_le_mul_self (by linarith) e
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1-f i by linarith)
    nlinarith [mul_nonneg (sq_nonneg (f i)) (show 0 ≤ 1-5*f i by linarith)]
  have hprod := prod_le_prod₀ (s:=T) (fun i _ => by have := hf i; linarith) hstep
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at hprod
  have hlog : 2*Real.exp (5*∑ i ∈ T,f i) ≤ (4:ℝ)^K := by
    have hw : 15/2*(∑ i ∈ T,f i)+1 ≤ 2*(K:ℝ) := by
      rw [← Rat.cast_le (K:=ℝ)] at weight
      push_cast at weight
      exact weight
    have ht : 0 ≤ ∑ i ∈ T, f i := sum_nonneg (fun i _ => hf i)
    have hl : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn : (1:ℝ) ≤ 2*K := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
      (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,show Real.log 4 = 2*Real.log 2 by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring]
    nlinarith
  have hd : 0 ≤ ∏ i ∈ T, (1-f i) := prod_nonneg (fun i hi => by linarith [hs i hi])
  have result : 2*(∏ i ∈ T, (1+4*f i)) ≤ (4:ℝ)^K * ∏ i ∈ T, (1-f i) := by
    refine le_trans (mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlog hd
  rw [← Rat.cast_le (K:=ℝ)]
  unfold amp dens
  push_cast
  simpa only [f,← mul_div_assoc] using result

theorem fast_block {B : ℕ → Finset ℕ} {S T : Finset ℕ} {C L W K : ℕ}
    (ctrl : Controlled B S C L) (ok : Ok B (S ∪ T)) (dis : Disjoint S T)
    (w : 0 < W) (large : 1 ≤ L) (bound : ∀ l ∈ T, l ≤ W)
    (hc : 2 * amp B T ≤ 4^K * dens B T) :
    Controlled B (S ∪ T) (C*(L*W)^K) (L*W) := by
  intro k N d r hd co hn
  have hn' : d*C*(L*W)^(k+K) ≤ N := by
    rw [pow_add]
    apply le_trans _ hn
    exact le_of_eq (by ring)
  have he := fast_error ctrl ok dis w large bound N d r (k+K) hd co hn'
  have hm := (ctrl (k+K) N d r hd (fun i hi => co i (mem_union_left _ hi)) (by
    have : L ≤ L*W := by simpa using Nat.mul_le_mul_left L (show 1 ≤ W from w)
    exact le_trans (by gcongr) hn')).1
  have main : mainTerm N d B (S ∪ T) = mainTerm N d B S * dens B T := by
    unfold mainTerm dens; rw [prod_union dis,mul_assoc]
  have hdens := (dens_bounds (B:=B) (T:=T) (fun i hi => ok i (mem_union_right _ hi))).1
  have hc' : 1 ≤ 4^K * dens B T := by linarith [amp_ge B T]
  have hpos : 0 ≤ mainTerm N d B S := le_trans (by positivity) hm
  rw [main]
  constructor
  · calc
      _ ≤ (4:ℚ)^k * (4^K * dens B T) := le_mul_of_one_le_right (by positivity) hc'
      _ = (4:ℚ)^(k+K) * dens B T := by rw [pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hdens
  · apply le_of_mul_le_mul_left _ (show (0:ℚ)<4^K by positivity)
    rw [pow_add] at he
    have h := mul_le_mul_of_nonneg_left hc hpos
    linarith


theorem discrepancy (N : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ)
    (hs : ∀ l ∈ S, Nat.Prime l) (hb : ∀ l ∈ S, ∀ b ∈ B l, b < l)
    (d r : ℕ) (hd : 0 < d) (hc : ∀ l ∈ S, d.Coprime l) :
    |((Pool N d r B S).card : ℚ) - mainTerm N d B S| ≤ budget B S := by
  induction S using Finset.induction_on generalizing d r with
  | empty => simpa [mainTerm,budget] using base_error N d r hd B
  | @insert l S hl ih =>
    have hprime := hs l (mem_insert_self _ _)
    have co := hc l (mem_insert_self _ _)
    have step := split_pool N d r l co B (hb l (mem_insert_self _ _)) S
    have ih₀ := ih (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    have ih₁ := ih₀ d r hd (fun i hi => hc i (mem_insert_of_mem hi))
    let error := fun b => ((Pool N (d*l) (join d l r b co) B S).card : ℚ) - mainTerm N (d*l) B S
    have ih₂ (b : ℕ) : |error b| ≤ budget B S := by
      apply ih₀ (d*l) _ (mul_pos hd hprime.pos)
      intro i hi
      have hh : i ∈ insert l S := mem_insert_of_mem hi
      exact Nat.coprime_mul_iff_left.mpr ⟨hc i hh,
        (Nat.coprime_primes hprime (hs i hh)).mpr (by rintro rfl; contradiction)⟩
    have es : |∑ b ∈ B l, error b| ≤ ((B l).card : ℚ) * budget B S := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using sum_le_sum (s:=B l) (fun b _ => ih₂ b)
    have e₁ : ((Pool N d r B (insert l S)).card : ℚ) - mainTerm N d B (insert l S) =
        (((Pool N d r B S).card : ℚ) - mainTerm N d B S) - ∑ b ∈ B l, error b := by
      have step' := congrArg (Nat.cast : ℕ → ℚ) step
      push_cast at step'
      unfold error mainTerm
      rw [prod_insert hl,sum_sub_distrib,sum_const,nsmul_eq_mul,← step']
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [e₁,budget,prod_insert hl]
    refine (abs_sub _ _).trans ?_
    unfold budget at ih₁ es
    linarith







lemma short_control {B : ℕ → Finset ℕ} {S : Finset ℕ} {z : ℕ} (hz : 2 ≤ z)
    (ok : Ok B S) (hi : ∀ l ∈ S, l ≤ z) (tiny : ∀ l ∈ S, l ≤ 64) :
    Controlled B S (z^36) 4 := by
  intro k N d r hd co hn
  have hc : S.card ≤ 18 := by
    refine le_trans (card_le_card (show S ⊆ Nat.primesLE 64 from
      fun l hl => Nat.mem_primesLE.mpr ⟨tiny l hl,(ok l hl).1⟩)) ?_
    decide
  have hl : (1:ℚ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hp : (0:ℚ) < z := by linarith
  have hb : budget B S ≤ (z:ℚ)^18 := by
    unfold budget
    apply le_trans _ (pow_le_pow_right₀ hl hc)
    rw [← prod_const]
    apply prod_le_prod₀ (by intros; positivity)
    intro l h
    exact_mod_cast (show 1+(B l).card ≤ z by have := (ok l h).2.2; have := hi l h; omega)
  have hM : 1 ≤ (z:ℚ)^18 * dens B S := by
    have hg : 1 ≤ (z:ℚ)^S.card * dens B S := by
      unfold dens
      rw [← prod_const,← prod_mul_distrib]
      apply one_le_prod₀
      intro l h
      have lh : (0:ℚ) < l := by exact_mod_cast (ok l h).1.pos
      have lc : ((B l).card : ℚ)+1 ≤ l := by exact_mod_cast (ok l h).2.2
      have lz : (l:ℚ) ≤ z := by exact_mod_cast hi l h
      have hm : 1 ≤ (l:ℚ)*(1-((B l).card : ℚ)/l) := by
        field_simp
        linarith
      refine hm.trans (mul_le_mul_of_nonneg_right lz ?_)
      rw [sub_nonneg,div_le_iff₀ lh,one_mul]
      linarith
    exact hg.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hc) (dens_bounds ok).1)
  have hN : (z:ℚ)^36*4^k ≤ (N:ℚ)/d := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<d),mul_comm,← mul_assoc]
    exact_mod_cast hn
  have hmain : (4:ℚ)^k * z^18 ≤ mainTerm N d B S := by
    change (4:ℚ)^k * z^18 ≤ (N:ℚ)/d * dens B S
    calc
      _ ≤ ((4:ℚ)^k*z^18)*(z^18*dens B S) := le_mul_of_one_le_right (by positivity) hM
      _ = ((z:ℚ)^36*4^k)*dens B S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (dens_bounds ok).1
  have he := discrepancy N B S (fun l h => (ok l h).1) (fun l h => (ok l h).2.1) d r hd co
  exact ⟨le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)) hmain,
    le_trans (mul_le_mul_of_nonneg_left (he.trans hb) (by positivity)) hmain⟩

theorem full_control (B : ℕ → Finset ℕ) (z : ℕ) (S : Finset ℕ) (hz : 2 ≤ z)
    (ok : Ok B S) (hi : ∀ l ∈ S, l ≤ z) (four : ∀ l ∈ S, (B l).card ≤ 4) :
    Controlled B S (z^80) (z^2) := by
  induction z using Nat.strong_induction_on generalizing S with
  | ind z ih =>
    by_cases small : z ≤ 64
    · exact control_mono (short_control hz ok hi (fun l h => (hi l h).trans small))
        (Nat.pow_le_pow_right (by omega) (by decide)) (by nlinarith)
    have hs : 2 ≤ z.sqrt := Nat.le_sqrt.mpr (by omega)
    have hsq : z.sqrt ^ 2 ≤ z := by rw [sq]; exact Nat.sqrt_le z
    let P := S.filter (fun l => l ≤ max 64 z.sqrt)
    let T := S \ P
    have hP : P ⊆ S := filter_subset _ _
    have hT : T ⊆ S := sdiff_subset
    have eq : P ∪ T = S := union_sdiff_of_subset hP
    have ht (l : ℕ) (hl : l ∈ T) : max 64 z.sqrt < l := by
      have hh := (mem_sdiff.mp hl)
      exact lt_of_not_ge (fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩))
    have ih' : Controlled B P (z^40) z := by
      have htop : ∀ l ∈ P, l ≤ max 64 z.sqrt := fun l h => (mem_filter.mp h).2
      have hgood : Ok B P := fun l h => ok l (hP h)
      by_cases sh : z.sqrt ≤ 64
      · simp only [max_eq_left sh] at htop
        exact control_mono (short_control hz hgood (fun l h => hi l (hP h)) htop)
          (Nat.pow_le_pow_right (by omega) (by decide)) (by omega)
      simp only [max_eq_right (not_le.mp sh).le] at htop
      have h := ih z.sqrt (Nat.sqrt_lt_self (by omega)) P hs hgood htop (fun i h => four i (hP h))
      exact control_mono h (by rw [show 80=2*40 by decide,pow_mul]; gcongr) hsq
    have lo (l : ℕ) (hl : l ∈ T) : 64 < l := (le_max_left _ _).trans_lt (ht l hl)
    have bound : ∀ l ∈ T, l ≤ z := fun l h => hi l (hT h)
    have tiny (l : ℕ) (h : l ∈ T) : ((B l).card : ℚ)/l ≤ 1/16 := by
      have h₁ : (64:ℚ) < l := by exact_mod_cast lo l h
      have h₂ : ((B l).card : ℚ) ≤ 4 := by exact_mod_cast four l (hT h)
      rw [div_le_iff₀ (by linarith : (0:ℚ) < l)]
      linarith
    have light : ∑ l ∈ T, ((B l).card : ℚ)/l ≤ 26/5 := by
      have h := high_harmonic (by omega : 64 < z) T (fun l h => (ok l (hT h)).1) (fun l h => (le_max_right _ _).trans_lt (ht l h)) bound (fun l h => lo l h)
      calc
        _ ≤ ∑ l ∈ T, 4 * ((1:ℚ)/l) := by
          apply sum_le_sum
          intro l hl
          rw [← mul_div_assoc,mul_one]
          exact div_le_div_of_nonneg_right (by exact_mod_cast four l (hT hl)) (by positivity)
        _ ≤ _ := by rw [← mul_sum]; linarith
    have h := fast_block (K:=20) ih' (show Ok B (P ∪ T) by rwa [eq])
      disjoint_sdiff (by omega : 0 < z)
      (by omega) bound (cost tiny (by push_cast; linarith))
    rw [eq] at h

    rw [← sq z] at h
    rwa [← pow_mul,← pow_add] at h

#print axioms full_control
end Barycenter.BoxSifting

-- barycenter-gowers/Banned.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Barycenter.BoxSifting

def opp (C l : ℕ) := (l-C%l)%l

def banned (A B Z l : ℕ) : Finset ℕ :=
  {opp (A+Z) l,(A-Z)%l,opp (B+Z) l,(B-Z)%l}

lemma four (A B Z l : ℕ) : (banned A B Z l).card ≤ 4 := card_le_four

lemma two_ok {A B Z : ℕ} (ha : Z ≤ A) (hb : Z ≤ B) (he : (A+B)%2 = 0) :
    (banned A B Z 2).card < 2 := by
  have h : banned A B Z 2 ⊆ {(A-Z)%2} := by
    intro i hi
    simp only [banned, opp, mem_insert, mem_singleton] at *
    omega
  exact (card_le_card h).trans_lt (by simp)

lemma three_ok {A B Z : ℕ} (ha : Z ≤ A) (hb : Z ≤ B)
    (h : admissible (A+B) (2*A)) :
    (banned A B Z 3).card < 3 := by
  have hu : banned A B Z 3 ⊆ {opp (A+Z) 3,(A-Z)%3} := by
    intro i hi
    simp only [banned,opp,mem_insert,mem_singleton,admissible] at *
    omega
  exact (card_le_card hu).trans_lt (lt_of_le_of_lt card_le_two (by decide))

lemma banned_ok {A B Z : ℕ} (ha : Z ≤ A) (hb : Z ≤ B)
    (he : (A+B)%2 = 0) (h : admissible (A+B) (2*A)) (z : ℕ) :
    Ok (banned A B Z) (Nat.primesLE z) := by
  intro l hl
  have hl' := (Nat.mem_primesLE.mp hl).2
  refine ⟨hl',?_,?_⟩
  · intro b hi
    simp only [banned,opp,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> exact Nat.mod_lt _ hl'.pos
  · have h2 := hl'.two_le
    have h4 : l ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hl'
    rcases (show l=2 ∨ l=3 ∨ 4<l by omega) with rfl|rfl|hl4
    · exact two_ok ha hb he
    · exact three_ok ha hb h
    · exact lt_of_le_of_lt (four ..) hl4

lemma plus_hit {i C l : ℕ} (hl : 0 < l) (h : l ∣ C+i) : i%l = opp C l := by
  have eq : C + (l-C%l) ≡ 0 [MOD l] := by
    have e := (Nat.mod_modEq C l).symm.add_right (l-C%l)
    rw [Nat.add_sub_of_le (Nat.mod_lt C hl).le] at e
    exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  exact Nat.ModEq.add_left_cancel' C ((Nat.modEq_zero_iff_dvd.mpr h).trans eq.symm)

lemma free {A B Z H z i : ℕ} (ha : Z+H ≤ A) (hb : Z+H ≤ B)
    (hi : i ∈ Pool H 1 0 (banned A B Z) (Nat.primesLE z)) :
    ∀ l ∈ Nat.primesLE z, ¬l ∣ A+(Z+i) ∧ ¬l ∣ A-(Z+i) ∧
      ¬l ∣ B+(Z+i) ∧ ¬l ∣ B-(Z+i) := by
  obtain ⟨ht,_,h⟩ := mem_filter.mp hi
  have hlt := mem_range.mp ht
  intro l hl
  have h0 := (Nat.mem_primesLE.mp hl).2.pos
  have hh := h l hl
  simp only [banned,mem_insert,mem_singleton,not_or] at hh
  refine ⟨fun hd => hh.1 (plus_hit h0 (by rwa [add_assoc])),fun hd => hh.2.1 ?_,
    fun hd => hh.2.2.1 (plus_hit h0 (by rwa [add_assoc])),fun hd => hh.2.2.2 ?_⟩
  · exact (Nat.modEq_iff_dvd' (show i ≤ A-Z by omega)).mpr (by rwa [Nat.sub_sub])
  · exact (Nat.modEq_iff_dvd' (show i ≤ B-Z by omega)).mpr (by rwa [Nat.sub_sub])

#print axioms banned_ok
#print axioms free
end
end Barycenter.Spectrum

-- barycenter-gowers/RoughMass.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Barycenter.BoxSifting BaryAverage.Local

def gain (z : ℕ) : ℝ := ∏ l ∈ Nat.primesLE z, (l:ℝ)/((l:ℝ)-1)

def rough (z n : ℕ) : ℝ :=
  if ∀ l ∈ Nat.primesLE z, ¬l ∣ n then gain z else 0

lemma gain_pos (z : ℕ) : 0 < gain z := by
  apply Finset.prod_pos
  intro l hl
  have h1 : (1:ℝ) < l := by exact_mod_cast (Nat.mem_primesLE.mp hl).2.one_lt
  exact div_pos (by linarith) (by linarith)

lemma rough_bounds (z n : ℕ) : 0 ≤ rough z n ∧ rough z n ≤ gain z := by
  have h := gain_pos z
  unfold rough
  split <;> exact ⟨by linarith,by linarith⟩

lemma step_factor {l v : ℕ} (hp : l.Prime) (hv : v < l) (hu : v ≤ 4) :
    (adjustment l)⁻¹ ≤ (1-(v:ℝ)/l)*((l:ℝ)/((l:ℝ)-1))^4 := by
  have h1 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have h0 : (0:ℝ) < l := by linarith
  have h2 : (l:ℝ)-1 ≠ 0 := by linarith
  refine le_trans (small_prime hp hv hu) (le_of_eq ?_)
  unfold weight
  field_simp

lemma factors {B : ℕ → Finset ℕ} {z : ℕ} (ok : Ok B (Nat.primesLE z))
    (hc : ∀ l, (B l).card ≤ 4) :
    Real.exp (-40) ≤ (∏ l ∈ Nat.primesLE z, (1-((B l).card:ℝ)/l))*(gain z)^4 := by
  unfold gain
  rw [←Finset.prod_pow,←Finset.prod_mul_distrib]
  exact lower_product (fun _ hl => (Nat.mem_primesLE.mp hl).2)
    (fun l hl => step_factor (ok l hl).1 (ok l hl).2.2 (hc l))

lemma pool_mass {B : ℕ → Finset ℕ} {z H : ℕ} (hz : 2 ≤ z) (hl : z^82 ≤ H)
    (ok : Ok B (Nat.primesLE z)) (hc : ∀ l, (B l).card ≤ 4) :
    (H:ℝ)*(∏ l ∈ Nat.primesLE z, (1-((B l).card:ℝ)/l)) ≤
    2*((Pool H 1 0 B (Nat.primesLE z)).card:ℝ) := by
  have ho := full_control B z _ hz ok (fun _ h => (Nat.mem_primesLE.mp h).1)
    (fun l _ => hc l)
  have hp : 1 * z^80 * (z^2)^1 ≤ H := by
    rw [one_mul,pow_one,←pow_add]
    exact hl
  obtain ⟨ha,hb⟩ := ho 1 H 1 0 (by decide) (by simp) hp
  rw [pow_one] at ha hb
  have hd := neg_le_abs (err B (Nat.primesLE z) H 1 0)
  unfold err at hd hb
  have hq : mainTerm H 1 B (Nat.primesLE z) ≤
      2*((Pool H 1 0 B (Nat.primesLE z)).card:ℚ) := by linarith only [ha,hb,hd]
  unfold mainTerm at hq
  rw [Nat.cast_one,div_one] at hq
  have hx := (Rat.cast_le (K:=ℝ)).mpr hq
  push_cast at hx
  exact hx

theorem pool_lower {A B Z : ℕ} (ha : Z ≤ A) (hb : Z ≤ B)
    (he : (A+B)%2 = 0) (h : admissible (A+B) (2*A)) {z H : ℕ}
    (hz : 2 ≤ z) (hl : z^82 ≤ H) :
    Real.exp (-40) * H / 2 ≤
      ((Pool H 1 0 (banned A B Z) (Nat.primesLE z)).card:ℝ) * (gain z)^4 := by
  have ok := banned_ok ha hb he h z
  have h1 := mul_le_mul_of_nonneg_right (factors ok (four A B Z))
    (Nat.cast_nonneg (α:=ℝ) H)
  have h2 := mul_le_mul_of_nonneg_right (pool_mass hz hl ok (four A B Z))
    (show 0 ≤ (gain z)^4 by positivity)
  linarith only [h1,h2]

#print axioms pool_lower
end
end Barycenter.Spectrum

-- barycenter-gowers/WeightedSums.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Barycenter.BoxSifting

def term (w : ℕ → ℝ) (A B x : ℕ) :=
  (w (A+x) * w (A-x)) * (w (B+x) * w (B-x))

def score (w : ℕ → ℝ) (A B Z H : ℕ) :=
  ∑ i ∈ range H, term w A B (Z+i)

theorem rough_score {A B Z z H : ℕ} (ha : Z+H ≤ A) (hb : Z+H ≤ B)
    (he : (A+B)%2 = 0) (h : admissible (A+B) (2*A))
    (hz : 2 ≤ z) (hl : z^82 ≤ H) :
    Real.exp (-40) * H / 2 ≤ score (rough z) A B Z H := by
  refine le_trans (pool_lower (by omega : Z ≤ A) (by omega : Z ≤ B) he h hz hl) ?_
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans (le_of_eq (sum_congr (s₂:=Pool H 1 0 (banned A B Z) (Nat.primesLE z))
    (g:=fun i => term (rough z) A B (Z+i)) rfl ?_)) ?_
  · intro i hi
    have hf := free ha hb hi
    unfold term rough
    rw [ite_eq_left (fun l h => (hf l h).1), ite_eq_left (fun l h => (hf l h).2.1),
        ite_eq_left (fun l h => (hf l h).2.2.1),ite_eq_left (fun l h => (hf l h).2.2.2)]
    ring
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro i _ _
    exact mul_nonneg (mul_nonneg (rough_bounds ..).1 (rough_bounds ..).1)
      (mul_nonneg (rough_bounds ..).1 (rough_bounds ..).1)

def theta (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

lemma theta_nonneg (n : ℕ) : 0 ≤ theta n := by
  unfold theta
  split
  next h => exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  next => exact le_rfl

lemma theta_le {n : ℕ} {L : ℝ} (hl : 0 ≤ L) (h : (n:ℝ) ≤ Real.exp L) :
    theta n ≤ L := by
  unfold theta
  split
  next hp => exact (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr h
  next => exact hl

def hits (A B Z H : ℕ) : Finset ℕ :=
  (range H).filter fun i => (A+(Z+i)).Prime ∧ (A-(Z+i)).Prime ∧
    (B+(Z+i)).Prime ∧ (B-(Z+i)).Prime

lemma prime_score {A B Z H : ℕ} {L : ℝ} (ha : Z+H ≤ A) (hb : Z+H ≤ B)
    (hl : 0 ≤ L) (hm : ((A+B:ℕ):ℝ) ≤ Real.exp L) :
    score theta A B Z H ≤ ((hits A B Z H).card:ℝ)*L^4 := by
  have hlt {n : ℕ} (hn : n ≤ A+B) : theta n ≤ L :=
    theta_le hl ((Nat.cast_le.mpr hn).trans hm)
  rw [←nsmul_eq_mul,←sum_const]
  unfold score
  refine le_trans (le_of_eq (Eq.symm (sum_subset (filter_subset _ _) ?_)))
    (sum_le_sum ?_)
  · intro i hi hu
    simp only [mem_filter,hi,true_and] at hu
    unfold term theta
    by_cases h1 : (A+(Z+i)).Prime
    · by_cases h2 : (A-(Z+i)).Prime
      · by_cases h3 : (B+(Z+i)).Prime
        · have h4 : ¬(B-(Z+i)).Prime := fun h4 => hu ⟨h1,h2,h3,h4⟩
          simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro i hi
    have ht := mem_range.mp (mem_filter.mp hi).1
    rw [show L^4 = L*L*(L*L) by ring]
    exact mul_le_mul
      (mul_le_mul (hlt (by omega)) (hlt (by omega)) (theta_nonneg _) hl)
      (mul_le_mul (hlt (by omega)) (hlt (by omega)) (theta_nonneg _) hl)
      (mul_nonneg (theta_nonneg _) (theta_nonneg _)) (mul_nonneg hl hl)

#print axioms rough_score
#print axioms prime_score
end
end Barycenter.Spectrum

-- barycenter-gowers/CycleWindow.lean
namespace Barycenter.Spectrum
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Barycenter.Uniform

abbrev Cycle (H : ℕ) := ZMod (16*H+1)

def mask (H : ℕ) (x : Cycle H) : ℝ := if x.val < H then 1 else 0

def liftAt (w : ℕ → ℝ) (J H : ℕ) (x : Cycle H) : ℝ :=
  let b := (x + (H:Cycle H)).val
  if b < 4*H then w (J-H+b) else 0

lemma double_bij (H : ℕ) :
    Function.Bijective (fun a : Cycle H => a+a) := by
  let b : Cycle H := ((8*H+1:ℕ):Cycle H)
  have hb : b+b = 1 := by
    unfold b
    rw [← Nat.cast_add,show 8*H+1+(8*H+1)=(16*H+1)+1 by omega,Nat.cast_add,
      ZMod.natCast_self,zero_add,Nat.cast_one]
  have hf : Function.LeftInverse (fun a => b*a) (fun a : Cycle H => a+a) := by
    intro a
    dsimp only
    rw [mul_add,←add_mul,hb,one_mul]
  exact (Finite.injective_iff_bijective).mp hf.injective

lemma mask_cap (H : ℕ) : cap (mask H) 1 := by
  intro x
  unfold mask
  split <;> norm_num

lemma mask_sum (H : ℕ) (F : Cycle H → ℝ) :
    ∑ x, mask H x * F x = ∑ i ∈ range H, F i := by
  have e : (univ : Finset (Cycle H)).filter (fun x => x.val < H) =
      (range H).image (fun i : ℕ => (i : Cycle H)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image,mem_range]
    constructor
    · exact fun hx => ⟨x.val,hx,ZMod.natCast_zmod_val x⟩
    · rintro ⟨i,hi,rfl⟩
      rwa [ZMod.val_natCast_of_lt (show i < 16*H+1 by omega)]
  simp only [mask,ite_mul,one_mul,zero_mul,←sum_filter,e]
  apply sum_image
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have h := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (show i < 16*H+1 by omega),
    ZMod.val_natCast_of_lt (show j < 16*H+1 by omega)] at h

lemma at_plus (w : ℕ → ℝ) {J H a t : ℕ} (hj : H ≤ J) (ha : a < 2*H)
    (ht : t < H) : liftAt w J H ((a:Cycle H) + t) = w (J+a+t) := by
  unfold liftAt
  have h : ((a:Cycle H) + t + H).val = a+t+H := by
    rw [←Nat.cast_add,←Nat.cast_add]
    exact ZMod.val_natCast_of_lt (by omega)
  simp only [h,ite_eq_left (show a+t+H<4*H by omega)]
  congr 1
  omega

lemma at_minus (w : ℕ → ℝ) {J H a t : ℕ} (hj : H ≤ J) (ha : a < 2*H)
    (ht : t < H) : liftAt w J H ((a:Cycle H) - t) = w (J+a-t) := by
  unfold liftAt
  have h : ((a:Cycle H) - t + H).val = a+H-t := by
    rw [sub_add_eq_add_sub,←Nat.cast_add,←Nat.cast_sub (show t ≤ a+H by omega)]
    exact ZMod.val_natCast_of_lt (by omega)
  simp only [h,ite_eq_left (show a+H-t<4*H by omega)]
  congr 1
  omega

#print axioms double_bij
#print axioms mask_sum
#print axioms at_minus
end
end Barycenter.Spectrum

-- barycenter-gowers/LiftCount.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Barycenter.Uniform

def dataset (w : ℕ → ℝ) (U V Z H : ℕ) : SquareData (Cycle H) where
  f := liftAt w (U+Z) H
  g := liftAt w (U-Z) H
  h := liftAt w (V+Z) H
  i := liftAt w (V-Z) H

lemma counts (w : ℕ → ℝ) {U V Z H a b : ℕ}
    (hu : Z+H ≤ U) (hv : Z+H ≤ V) (ha : a < 2*H) (hb : b < 2*H) :
    count (dataset w U V Z H) (mask H) a b = score w (U+a) (V+b) Z H := by
  unfold count dataset Uniform.four score
  dsimp only
  simp_rw [mul_assoc]
  rw [mask_sum]
  refine sum_congr rfl fun t ht => ?_
  have hi := mem_range.mp ht
  rw [at_plus w (by omega : H ≤ U+Z) ha hi,at_minus w (by omega : H ≤ U-Z) ha hi,
      at_plus w (by omega : H ≤ V+Z) hb hi,at_minus w (by omega : H ≤ V-Z) hb hi]
  unfold term
  rw [show U+Z+a+t=U+a+(Z+t) by omega,show V+Z+b+t=V+b+(Z+t) by omega,
      show U-Z+a-t=U+a-(Z+t) by omega,show V-Z+b-t=V+b-(Z+t) by omega]
  ring

/-- Only the last field involves a Gowers norm. -/
structure Input (N H z : ℕ) (L δ : ℝ) : Prop where
  cap_gain : gain z ≤ L
  cap_log : ((5*N:ℕ):ℝ) ≤ Real.exp L
  delta : 0 ≤ δ
  uniform : ∀ J : ℕ, N ≤ 4*(J-H-1) → J ≤ 4*N →
    small (liftAt theta J H - liftAt (rough z) J H) δ

lemma Input.log_nonneg {N H z : ℕ} {L δ : ℝ} (h : Input N H z L δ) : 0 ≤ L :=
  (gain_pos z).le.trans h.cap_gain

lemma lift_cap {w : ℕ → ℝ} {J H N : ℕ} {L : ℝ} (hj : J ≤ 4*N) (hh : 4*H ≤ N)
    (hl : 0 ≤ L) (hc : ∀ n ≤ 5*N, 0 ≤ w n ∧ w n ≤ L) :
    cap (liftAt w J H) L := by
  intro x
  unfold liftAt
  dsimp only
  split
  next ht =>
    have hu := hc (J-H+(x+H).val) (by omega)
    rw [abs_of_nonneg hu.1]
    exact hu.2
  next => rwa [abs_zero]

def room (N H Z U : ℕ) := N ≤ 4*(U-Z-H-1) ∧ U+Z ≤ 4*N ∧ Z+H ≤ U

lemma matched {N H Z U V z : ℕ} {L δ : ℝ}
    (h : Input N H z L δ) (hh : 4*H ≤ N) (hu : room N H Z U) (hv : room N H Z V) :
    paired (dataset theta U V Z H) (dataset (rough z) U V Z H) L δ := by
  have hc : ∀ n ≤ 5*N, 0 ≤ theta n ∧ theta n ≤ L := by
    intro n hn
    exact ⟨theta_nonneg _,theta_le h.log_nonneg ((Nat.cast_le.mpr hn).trans h.cap_log)⟩
  have hr : ∀ n ≤ 5*N, 0 ≤ rough z n ∧ rough z n ≤ L :=
    fun n _ => ⟨(rough_bounds z n).1,(rough_bounds z n).2.trans h.cap_gain⟩
  unfold room at hu hv
  unfold paired dataset
  dsimp only
  exact ⟨h.uniform _ (by omega) (by omega),h.uniform _ (by omega) (by omega),
    h.uniform _ (by omega) (by omega),h.uniform _ (by omega) (by omega),
    lift_cap (by omega) hh h.log_nonneg hc,lift_cap (by omega) hh h.log_nonneg hc,
    lift_cap (by omega) hh h.log_nonneg hc,lift_cap (by omega) hh h.log_nonneg hc,
    lift_cap (by omega) hh h.log_nonneg hr,lift_cap (by omega) hh h.log_nonneg hr,
    lift_cap (by omega) hh h.log_nonneg hr,lift_cap (by omega) hh h.log_nonneg hr⟩

#print axioms counts
#print axioms matched
end
end Barycenter.Spectrum

-- barycenter-gowers/SparseMass.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Barycenter.Uniform

def sparse (H : ℕ) (L : ℝ) (c : ℕ) :=
  (c:ℝ) * L^4 ≤ Real.exp (-40) * H / 4

lemma sparse_mono {a b H : ℕ} {L : ℝ} (h : sparse H L b) (hab : a ≤ b) :
    sparse H L a :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity : 0 ≤ L^4)).trans h

def bad (A B Z H : ℕ) (L : ℝ) : Prop :=
  (A+B)%2 = 0 ∧ admissible (A+B) (2*A) ∧
    sparse H L (hits A B Z H).card

def encode (H : ℕ) (s : ℕ × ℕ) : Cycle H × Cycle H := (s.1,s.2)

lemma encode_inj {H : ℕ} {F : Finset (ℕ × ℕ)}
    (h : ∀ s ∈ F, s.1 < 2*H ∧ s.2 < 2*H) :
    Set.InjOn (encode H) F := by
  intro s hs t ht e
  obtain ⟨hs1,hs2⟩ := h s hs
  obtain ⟨ht1,ht2⟩ := h t ht
  have h1 := congrArg (fun z : Cycle H × Cycle H => z.1.val) e
  have h2 := congrArg (fun z : Cycle H × Cycle H => z.2.val) e
  dsimp only [encode] at h1 h2
  rw [ZMod.val_natCast_of_lt (show s.1<16*H+1 by omega),
      ZMod.val_natCast_of_lt (show t.1<16*H+1 by omega)] at h1
  rw [ZMod.val_natCast_of_lt (show s.2<16*H+1 by omega),
      ZMod.val_natCast_of_lt (show t.2<16*H+1 by omega)] at h2
  exact Prod.ext h1 h2

theorem sparse_mass {N H z U V Z : ℕ} {L δ : ℝ} (h : Input N H z L δ)
    (hh : 4*H ≤ N) (hu : room N H Z U) (hv : room N H Z V)
    (hz : 2 ≤ z) (hl : z^82 ≤ H) (F : Finset (ℕ × ℕ))
    (hF : ∀ s ∈ F, s.1 < 2*H ∧ s.2 < 2*H ∧ U+s.1+(V+s.2) ≤ 5*N ∧
      bad (U+s.1) (V+s.2) Z H L) :
    (F.card:ℝ) * (Real.exp (-40) * H / 4) ≤ 4*δ*L^3*((16*H+1:ℕ):ℝ)^3 := by
  have hs := matched h hh hu hv
  have hin := encode_inj (F:=F) (H:=H) (fun s ht => ⟨(hF s ht).1,(hF s ht).2.1⟩)
  have hu' := hu.2.2
  have hv' := hv.2.2
  have ht : Fintype.card (Cycle H) = 16*H+1 := ZMod.card _
  rw [←ht,← card_image_of_injOn hin]
  refine Uniform.rare (double_bij H) h.delta hs (mask_cap H) _ ?_ ?_
  · intro x hx
    obtain ⟨s,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb,_,he,hg,_⟩ := hF s hm
    dsimp only [encode]
    rw [counts _ hu' hv' ha hb]
    have h1 := rough_score (by omega) (by omega) he hg hz hl (Z:=Z)
    linarith only [h1]
  · intro x hx
    obtain ⟨s,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb,hn,_,_,hp⟩ := hF s hm
    dsimp only [encode]
    rw [counts _ hu' hv' ha hb]
    exact (prime_score (by omega) (by omega) h.log_nonneg
      ((Nat.cast_le.mpr hn).trans h.cap_log)).trans hp

def cost (H : ℕ) (δ L : ℝ) :=
  80000 * Real.exp 40 * δ * L^3 * (H:ℝ)^2

lemma cost_bound {H c : ℕ} {δ L : ℝ} (hh : 0 < H) (hd : 0 ≤ δ) (hl : 0 ≤ L)
    (h : (c:ℝ) * (Real.exp (-40) * H / 4) ≤ 4*δ*L^3*((16*H+1:ℕ):ℝ)^3) :
    (c:ℝ) ≤ cost H δ L := by
  have hh' : (1:ℝ) ≤ H := by exact_mod_cast hh
  have h1 : ((16*H+1:ℕ):ℝ)^3 ≤ (17*H:ℝ)^3 := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 := h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [Real.exp_neg] at h2
  unfold cost
  field_simp at h2
  linarith only [h2,show 0 ≤ Real.exp 40*δ*L^3*(H:ℝ)^2 by positivity]

#print axioms sparse_mass
#print axioms cost_bound
end
end Barycenter.Spectrum

-- barycenter-gowers/Band.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


/-- The child labels at distances in the prescribed interval about A. -/
def band (m A Z H : ℕ) :=
  (fiber m (2*A)).filter fun r => Z ≤ Nat.dist A r.2 ∧ Nat.dist A r.2 < Z+H

def orient (p s A Z i : ℕ) : ℕ × ℕ :=
  if p ≤ s then (A+(Z+i),A-(Z+i)) else (A-(Z+i),A+(Z+i))

lemma orientation_inj (p s A Z : ℕ) : Function.Injective (orient p s A Z) := by
  intro i j he
  unfold orient at he
  split at he <;> simp only [Prod.mk.injEq] at he <;> omega

lemma loc_bounds {p s e j Z H : ℕ} (hm : mid (p+s) p) (hj : j ≤ 6)
    (hz : 4 ≤ Z) (hh : 8*(Z+H) ≤ p+s) :
    Z+H+4 ≤ center p e j ∧
    center p e j + (Z+H) + 4 ≤ total p s e ∧
    center p e j + center s e (6-j) = total p s e := by
  unfold mid at hm
  unfold center total
  omega

lemma blocked_band {p s e j Z H : ℕ} (hm : mid (p+s) p) (hj : j ≤ 6)
    (hz : 4 ≤ Z) (hh : 8*(Z+H) ≤ p+s) (h : ¬legal p s e j) :
    band (total p s e) (center p e j) Z H = ∅ := by
  obtain ⟨h1,h2,_⟩ := loc_bounds hm hj hz hh (e:=e)
  have hp : 4 ≤ p := by unfold mid at hm;omega
  apply eq_empty_of_forall_notMem
  rintro ⟨q,r⟩ hx
  obtain ⟨hf,_,hu⟩ := mem_filter.mp hx
  have h3 := (forced (by unfold total;omega) (mt (legal_iff hp).mpr h) hf).1
  dsimp only [Nat.dist] at hu
  omega

theorem hits_band {p s e j Z H : ℕ} (hm : mid (p+s) p) (hj : j ≤ 6)
    (hz : 4 ≤ Z) (hh : 8*(Z+H) ≤ p+s) :
    (hits (center p e j) (center s e (6-j)) Z H).card ≤
      (band (total p s e) (center p e j) Z H).card := by
  obtain ⟨h1,h2,he⟩ := loc_bounds hm hj hz hh (e:=e)
  rw [←card_image_of_injective _ (orientation_inj p s (center p e j) Z)]
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨ht,ha,hb,hc,hd⟩ := mem_filter.mp hi
  have hi' := mem_range.mp ht
  have hplus : center p e j+(Z+i) ∈ labels (total p s e) := by
    refine label_mem.mpr ⟨by omega,ha,?_⟩
    rwa [show total p s e-(center p e j+(Z+i)) = center s e (6-j)-(Z+i) by omega]
  have hminus : center p e j-(Z+i) ∈ labels (total p s e) := by
    refine label_mem.mpr ⟨by omega,hb,?_⟩
    rwa [show total p s e-(center p e j-(Z+i)) = center s e (6-j)+(Z+i) by omega]
  unfold orient
  split
  · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hplus,hminus⟩,?_,?_,?_⟩,?_,?_⟩ <;>
      simp only [mid,Nat.dist,center,total] at * <;> omega
  · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hminus,hplus⟩,?_,?_,?_⟩,?_,?_⟩ <;>
      simp only [mid,Nat.dist,center,total] at * <;> omega

#print axioms blocked_band
#print axioms hits_band
end
end Barycenter.Spectrum

-- barycenter-gowers/BoxCost.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


structure Scale (N H Z z : ℕ) : Prop where
  big : 256 ≤ N
  pos : 0 < H
  short : 64*H ≤ N
  start : 4 ≤ Z
  finish : 8*(Z+H) ≤ N
  prime : 2 ≤ z
  sieve : z^82 ≤ H

def InBox (N H P S p s : ℕ) :=
  P ≤ p ∧ p < P+H ∧ S ≤ s ∧ s < S+H ∧ N ≤ p+s ∧ p+s ≤ 2*N ∧ mid (p+s) p

def jump (P S : ℕ) (t : ℕ × ℕ) := (2*(t.1-P),2*(t.2-S))

lemma geometry {N H Z z P S p s e j : ℕ} (h : Scale N H Z z)
    (ht : InBox N H P S p s) (he : e ≤ 1) (hj : j ≤ 6) :
    room N H Z (center P e j) ∧ room N H Z (center S e (6-j)) ∧
    center P e j + 2*(p-P) = center p e j ∧
    center S e (6-j) + 2*(s-S) = center s e (6-j) := by
  obtain ⟨h1,_,h2,_,h3,_⟩ := h
  unfold InBox mid at ht
  unfold room center
  omega

lemma jump_inj {N H P S : ℕ} {F : Finset (ℕ × ℕ)}
    (h : ∀ t ∈ F, InBox N H P S t.1 t.2) :
    Set.InjOn (jump P S) F := by
  intro s hs t ht he
  have hs' := h s hs
  have ht' := h t ht
  simp only [jump,Prod.mk.injEq,InBox] at he hs' ht'
  exact Prod.ext (by omega) (by omega)

def low (H Z e j : ℕ) (L : ℝ) (t : ℕ × ℕ) :=
  legal t.1 t.2 e j ∧ sparse H L
    (band (total t.1 t.2 e) (center t.1 e j) Z H).card

lemma low_to_bad {N H Z z P S p s e j : ℕ} {L : ℝ} (h : Scale N H Z z)
    (ht : InBox N H P S p s) (he : e ≤ 1) (hj : j ≤ 6)
    (hf : low H Z e j L (p,s)) :
    2*(p-P) < 2*H ∧ 2*(s-S) < 2*H ∧
    center P e j+2*(p-P)+(center S e (6-j)+2*(s-S)) ≤ 5*N ∧
    bad (center P e j+2*(p-P)) (center S e (6-j)+2*(s-S)) Z H L := by
  obtain ⟨_,_,ha,hb⟩ := geometry h ht he hj
  rw [ha,hb]
  obtain ⟨h0,_,_,hz,hh,_,_⟩ := h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := ht
  obtain ⟨hg,hf⟩ := hf
  have hp : 4 ≤ p := by unfold mid at h7;omega
  have hm := (loc_bounds h7 hj hz (hh.trans h5) (e:=e)).2.2
  refine ⟨by omega,by omega,?_,?_,?_,sparse_mono hf (hits_band h7 hj hz (hh.trans h5))⟩
  · rw [hm]; unfold total;omega
  · rw [hm]; unfold total;omega
  · rw [hm]; exact (legal_iff hp).mp hg

theorem box_cost {N H Z z P S e j : ℕ} {L δ : ℝ} (h : Scale N H Z z)
    (ha : Input N H z L δ) (he : e ≤ 1) (hj : j ≤ 6) (F : Finset (ℕ × ℕ))
    (ht : ∀ t ∈ F, InBox N H P S t.1 t.2 ∧ low H Z e j L t) :
    (F.card:ℝ) ≤ cost H δ L := by
  rcases F.eq_empty_or_nonempty with rfl|⟨t,ht'⟩
  · rw [card_empty,Nat.cast_zero]
    unfold cost
    have := ha.delta
    have := ha.log_nonneg
    positivity
  obtain ⟨hu,hv,_,_⟩ := geometry h (ht t ht').1 he hj
  have hin := jump_inj (F:=F) (fun a h => (ht a h).1)
  rw [←card_image_of_injOn hin]
  refine cost_bound h.pos ha.delta ha.log_nonneg (sparse_mass ha
    ((Nat.mul_le_mul_right H (show 4 ≤ 64 by decide)).trans h.short) hu hv h.prime h.sieve _ ?_)
  intro s hs
  obtain ⟨a,hf,rfl⟩ := mem_image.mp hs
  exact low_to_bad h (ht a hf).1 he hj (ht a hf).2

#print axioms low_to_bad
#print axioms box_cost
end
end Barycenter.Spectrum

-- barycenter-gowers/ShortBoxes.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


def plane (N H P S : ℕ) : Finset (ℕ × ℕ) :=
  (Ico P (P+H) ×ˢ Ico S (S+H)).filter fun t => InBox N H P S t.1 t.2

def defects (N H P S Z : ℕ) (L : ℝ) :=
  (range 2 ×ˢ range 7).biUnion fun b =>
    (plane N H P S).filter (low H Z b.1 b.2 L)

def plenty (H : ℕ) (L : ℝ) (c : ℕ) :=
  Real.exp (-40) * H < 4*(c:ℝ)*L^4

def AllBands (H Z : ℕ) (L : ℝ) (p s : ℕ) : Prop :=
  ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
    let m := total p s e
    let A := center p e j
    (legal p s e j → plenty H L (band m A Z H).card) ∧
    (¬legal p s e j → band m A Z H = ∅ ∧ (fiber m (2*A)).card ≤ 1 ∧
      (¬(m-3).Prime → fiber m (2*A) = ∅))

lemma plenty_pos {H c : ℕ} {L : ℝ} (h : plenty H L c) : 0 < c := by
  by_contra! hn
  have he : c=0 := by omega
  rw [plenty,he,Nat.cast_zero,mul_zero,zero_mul] at h
  exact not_lt_of_ge (by positivity) h

theorem defect_cost {N H Z z : ℕ} {L δ : ℝ} (h : Scale N H Z z)
    (ha : Input N H z L δ) (P S : ℕ) :
    ((defects N H P S Z L).card:ℝ) ≤ 14 * cost H δ L := by
  unfold defects
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (g:=fun _ => cost H δ L) ?_).trans ?_
  · intro b hb
    obtain ⟨he,hj⟩ := mem_product.mp hb
    rw [mem_range] at he hj
    refine box_cost (P:=P) (S:=S) h ha (Nat.le_of_lt_succ he) (Nat.le_of_lt_succ hj) _
      (fun t ht => ?_)
    obtain ⟨ht,hf⟩ := mem_filter.mp ht
    exact ⟨(mem_filter.mp ht).2,hf⟩
  · rw [sum_const,card_product,card_range,card_range,nsmul_eq_mul]
    norm_num

theorem all_of_outside {N H P S Z z p s : ℕ} {L : ℝ} (h : Scale N H Z z)
    (ht : InBox N H P S p s) (hf : (p,s) ∉ defects N H P S Z L) :
    AllBands H Z L p s := by
  have hu : (p,s) ∈ plane N H P S := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨ht.1,ht.2.1⟩,
      mem_Ico.mpr ⟨ht.2.2.1,ht.2.2.2.1⟩⟩,ht⟩
  intro e j he hj
  dsimp only
  constructor
  · intro hg
    unfold plenty
    by_contra! hb
    refine hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
      ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩,
        mem_filter.mpr ⟨hu,hg,?_⟩⟩)
    unfold sparse
    dsimp only
    linarith only [hb]
  · intro hg
    obtain ⟨_,_,_,_,hn,_,hm⟩ := ht
    have hz := h.start
    have hh := h.finish.trans hn
    have h1 := blocked_band hm hj hz hh hg
    unfold mid at hm
    have h2 := sharp_list (by omega) (by omega) (by omega) hj hg
    exact ⟨h1,h2.1,h2.2.1⟩

/-- Both child branches and all seven signed displacements at once. -/
theorem short_boxes {N H Z z : ℕ} {L δ : ℝ} (h : Scale N H Z z)
    (ha : Input N H z L δ) (P S : ℕ) :
    ∃ E : Finset (ℕ × ℕ), (E.card:ℝ) ≤ 14 * cost H δ L ∧
      ∀ p s, InBox N H P S p s → (p,s) ∉ E → AllBands H Z L p s :=
  ⟨_,defect_cost h ha P S,fun _ _ ht hf => all_of_outside h ht hf⟩

#print axioms short_boxes
end
end Barycenter.Spectrum

-- barycenter-gowers/Panels.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


def panel (X H : ℕ) (L : ℝ) :=
  (range 512 ×ˢ range 512).biUnion fun b =>
    defects (2*X) H (H*b.1) (H*b.2) 4 L

lemma panel_cost {X H z : ℕ} {L δ : ℝ} (h : Scale (2*X) H 4 z)
    (ha : Input (2*X) H z L δ) :
    ((panel X H L).card:ℝ) ≤ 3670016 * cost H δ L := by
  unfold panel
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (g:=fun _ => 14 * cost H δ L)
    (fun b _ => defect_cost h ha (H*b.1) (H*b.2))).trans ?_
  rw [sum_const,card_product,card_range,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

lemma cell {H t : ℕ} (ht : t < 512*H) :
    t/H ∈ range 512 ∧ H*(t/H) ≤ t ∧ t < H*(t/H)+H := by
  have hh : 0 < H := by omega
  have hl := Nat.mod_lt t hh
  have he := Nat.mod_add_div t H
  exact ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr ht),by omega,by omega⟩

theorem panel_outside {X H z p s : ℕ} {L : ℝ} (h : Scale (2*X) H 4 z)
    (hh : 4*X < 512*H) (hn : p+s ∈ Icc (2*X) (4*X)) (hm : mid (p+s) p)
    (hf : (p,s) ∉ panel X H L) : AllBands H 4 L p s := by
  obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
  obtain ⟨ha,hp,hp'⟩ := cell (show p < 512*H by omega)
  obtain ⟨hb,hs,hs'⟩ := cell (show s < 512*H by omega)
  apply all_of_outside (P:=H*(p/H)) (S:=H*(s/H)) h ⟨hp,hp',hs,hs',hn,by omega,hm⟩
  intro ht
  apply hf
  unfold panel
  rw [mem_biUnion]
  refine ⟨(p/H,s/H),?_,ht⟩
  rw [mem_product]
  exact ⟨ha,hb⟩

lemma band_choices {p s e j Z H d : ℕ} (hp : 4 ≤ p) (hj : j ≤ 6)
    (hd : Nat.dist (2*j) 6 ≤ d) :
    band (total p s e) (center p e j) Z H ⊆ choices (p+s) p e d := by
  rintro ⟨q,r⟩ hx
  obtain ⟨hu,hne,hm,hy⟩ := mem_filter.mp (mem_filter.mp hx).1
  refine mem_filter.mpr ⟨hu,hne,hm,?_⟩
  rw [hy,exact_deviation hp hj]
  exact hd

lemma lift_plenty {H c c' : ℕ} {L : ℝ} (h : plenty H L c) (hc : c ≤ c') :
    plenty H L c' := by
  refine lt_of_lt_of_le h ?_
  have h0 : (c:ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem typical_parent {n p H : ℕ} {L : ℝ} (hn : 32 ≤ n) (hp : p ∈ parents n)
    (h : AllBands H 4 L p (n-p)) :
    plenty H L (choices n p 0 0).card ∧
    plenty H L (choices n p 1 2).card ∧
    (n%3 ≠ 0 → plenty H L (choices n p 1 0).card) ∧
    (n%3 = 0 → (choices n p 1 1).card ≤ 1) := by
  obtain ⟨hi,hm⟩ := mem_filter.mp hp
  obtain ⟨hlt,hp',hs⟩ := label_mem.mp hi
  unfold mid at hm
  have eq : p+(n-p)=n := by omega
  obtain ⟨h0,h1,j,hj,hg⟩ := central_class hp' hs (by omega) (by omega)
  rw [mem_Icc] at hj
  have aux (e j d : ℕ) (he : e≤1) (hj : j≤6) (hd : Nat.dist (2*j) 6 ≤ d)
      (hc : legal p (n-p) e j) : plenty H L (choices n p e d).card := by
    have hc' := (h e j he hj).1 hc
    have hsub := band_choices (p:=p) (s:=n-p) (e:=e) (Z:=4) (H:=H) (by omega) hj hd
    rw [eq] at hsub
    exact lift_plenty hc' (card_le_card hsub)
  rw [eq] at h1
  exact ⟨aux 0 3 0 (by decide) (by decide) (by decide) h0,
    aux 1 j 2 (by decide) (by omega) (by unfold Nat.dist;omega) hg,
    fun h3 => aux 1 3 0 (by decide) (by decide) (by decide) (h1.mpr h3),
    fun h3 => (near_forced hn h3 hp).2.1⟩

#print axioms panel_cost
#print axioms panel_outside
#print axioms typical_parent
end
end Barycenter.Spectrum


-- Only central-label counts are needed here. Weighted local window estimates
-- are adapted from lixiang90/AnalyticNumberTheory-Lean, Copyright 2026
-- AnalyticNumberTheory-Lean contributors, Apache License 2.0 (antsrc/LICENSE).
-- The prime-power and growth estimates use the cutoff window in Window.lean.
namespace PairWindow
def R (n : ℕ) := (Finset.range n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
theorem mem {n p : ℕ} : p ∈ R n ↔ p < n ∧ Nat.Prime p ∧ Nat.Prime (n-p) := by
  simp [R]

theorem flip {n p : ℕ} (hp : p ∈ R n) : n-p ∈ R n := by
  obtain ⟨hlt,hp,hq⟩ := mem.mp hp
  exact mem.mpr ⟨Nat.sub_lt (by omega) hp.pos, hq, by rwa [Nat.sub_sub_self hlt.le]⟩

end PairWindow
namespace PairWindow.Mean
open Real
noncomputable section
structure Scale (L ρ ε : ℝ) : Prop where
  large : 10 ≤ L
  power : ρ = 1/L^6
  small : 0 < ε
  slow : 144*log L ≤ ε*L^2
  negligible : 32*L^2*ρ ≤ ε
  tiny : ε ≤ 1/100
  decay : ε*L ≤ 1

variable {L ρ ε x T : ℝ}

lemma rho_pos (h : Scale L ρ ε) : 0 < ρ := by
  have hl := h.large
  rw [h.power]
  positivity

lemma rho_small (h : Scale L ρ ε) : ρ ≤ ε := by
  have hr := rho_pos h
  have he : 1 ≤ 32*L^2 := by nlinarith [h.large]
  exact (le_mul_of_one_le_left hr.le he).trans h.negligible

def tol (L : ℝ) := 1/(1000000*L)
def precision (L : ℝ) := 1/L^6

end
end PairWindow.Mean

namespace PairWindow.Mean
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

def pairCost (m p : ℕ) := log p * log (m-p:ℕ)
def mask (m N : ℕ) := (R m).filter fun i => i ≤ N ∧ m-i ≤ N
def gold (m N : ℕ) := ∑ i ∈ mask m N, pairCost m i
def span (m N : ℕ) := N+N+1-m
def loss (m N : ℕ) (s : ℝ) := |gold m N-s*span m N|

lemma cost_pos (m p : ℕ) : 0 ≤ pairCost m p :=
  mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

lemma cost_bounded {m p : ℕ} (hp : p ∈ R m) : pairCost m p ≤ (log m)^2 := by
  obtain ⟨ha,hb,hc⟩ := mem.mp hp
  rw [sq]
  exact mul_le_mul (log_le_log (by exact_mod_cast hb.pos) (by exact_mod_cast ha.le))
    (log_le_log (by exact_mod_cast hc.pos) (by exact_mod_cast Nat.sub_le m p))
    (log_natCast_nonneg _) (log_natCast_nonneg _)

lemma mask_iff {m N p : ℕ} (hn : N < m) :
    p ∈ mask m N ↔ p ∈ Icc (m-N) N ∧ p.Prime ∧ (m-p).Prime := by
  rw [mask,mem_filter,mem,mem_Icc]
  grind

lemma zero_loss {m N : ℕ} (s : ℝ) (h : 2*N < m) : loss m N s = 0 := by
  have he : mask m N = ∅ := by
    ext p
    rw [mask_iff (by omega : N < m),mem_Icc]
    simp only [notMem_empty,iff_false]
    omega
  have h0 : span m N = 0 := by unfold span;omega
  simp [loss,gold,he,h0]

lemma mask_subset {m j k : ℕ} (hj : j ≤ k) : mask m j ⊆ mask m k :=
  monotone_filter_right _ (fun _ _ hh => ⟨hh.1.trans hj,hh.2.trans hj⟩)

lemma card_change {m j k : ℕ} :
    (mask m k \ mask m j).card ≤ 2*(k-j) := by
  have hs : mask m k \ mask m j ⊆ Ioc j k ∪ (Ioc j k).image (m-·) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨hh,hl,hu⟩ := mem_filter.mp h1
    by_cases he : j < p
    · exact mem_union_left _ (mem_Ioc.mpr ⟨he,hl⟩)
    have hf : j < m-p := lt_of_not_ge (fun h => h2 (mem_filter.mpr ⟨hh,le_of_not_gt he,h⟩))
    exact mem_union_right _ (mem_image.mpr
      ⟨m-p,mem_Ioc.mpr ⟨hf,hu⟩,Nat.sub_sub_self (mem.mp hh).1.le⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [two_mul,←Nat.card_Ioc]
  exact Nat.add_le_add_left card_image_le _

lemma growth {m j k : ℕ} (hj : j ≤ k) :
    gold m j ≤ gold m k ∧ gold m k ≤ gold m j + (2*(k-j:ℕ):ℝ)*(log m)^2 := by
  constructor
  · exact sum_le_sum_of_subset_of_nonneg (mask_subset hj) fun p _ _ => cost_pos m p
  apply sub_le_iff_le_add'.mp
  rw [gold,gold,←sum_sdiff_eq_sub (mask_subset hj)]
  calc
    _ ≤ ∑ _ ∈ mask m k \ mask m j, (log m)^2 :=
      sum_le_sum (fun _ hh => cost_bounded (mem_filter.mp (mem_sdiff.mp hh).1).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_change (m:=m) (j:=j) (k:=k))
        (sq_nonneg _)

lemma coarse_loss {m j k d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (hj : j ≤ k) (hk : k ≤ j+d) (hl : loss m j s ≤ d) :
    loss m k s ≤ (1+2*s+2*(log m)^2)*d := by
  have hu : ((span m j):ℝ) ≤ (span m k:ℝ) := by
    exact_mod_cast (show span m j ≤ span m k by unfold span;omega)
  have hv : (span m k:ℝ) ≤ (span m j:ℝ) + 2*d := by
    exact_mod_cast (show span m k ≤ span m j+2*d by unfold span;omega)
  have he : ((k-j:ℕ):ℝ) ≤ d := by exact_mod_cast (show k-j ≤ d by omega)
  have h0 : 0 ≤ s := by linarith
  obtain ⟨h1,h2⟩ := growth (m:=m) hj
  obtain ⟨h3,h4⟩ := abs_le.mp hl
  rw [loss,abs_le]
  constructor <;> linarith only [h1,h2,h3,h4,mul_le_mul_of_nonneg_left hu h0,
    mul_le_mul_of_nonneg_left hv h0,mul_le_mul_of_nonneg_right he (sq_nonneg (log m)),
    mul_nonneg h0 (Nat.cast_nonneg (α:=ℝ) d),
    mul_nonneg (sq_nonneg (log m)) (Nat.cast_nonneg (α:=ℝ) d)]

#print axioms coarse_loss
end
end PairWindow.Mean

/- MeanLoss.lean -/

namespace PairWindow.Mean
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def errorAt (s : ℝ) (m j : ℕ) := if j < m then loss m j s else 0
def bill (X m : ℕ) (s : ℝ) := ∑ j ∈ Icc X (8*X), errorAt s m j

lemma errorAt_nn (s : ℝ) (m j : ℕ) : 0 ≤ errorAt s m j := by
  unfold errorAt loss
  split
  · exact abs_nonneg _
  · exact le_rfl

lemma bill_nn (X m : ℕ) (s : ℝ) : 0 ≤ bill X m s :=
  sum_nonneg fun j _ => errorAt_nn s m j

lemma small_near {X m d k : ℕ} {s : ℝ}
    (hx : 1 ≤ X) (hm : 2*X ≤ m) (hu : m ≤ 8*X) (hk : k < m)
    (hb : bill X m s ≤ (d:ℝ)^2) :
    ∃ j, j ≤ k ∧ k ≤ j+d ∧ loss m j s ≤ d := by
  by_cases ha : k-d < X
  · exact ⟨k-d,Nat.sub_le _ _,by omega,by rw [zero_loss s (by omega : 2*(k-d) < m)]; positivity⟩
  have hs : Icc (k-d) k ⊆ Icc X (8*X) := Icc_subset_Icc (by omega) (by omega)
  have he : (∑ j ∈ Icc (k-d) k, errorAt s m j) ≤ (d:ℝ)^2 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => errorAt_nn s m j)).trans hb
  by_contra! h
  have hi : (∑ _ ∈ Icc (k-d) k, (d:ℝ)) < ∑ j ∈ Icc (k-d) k, errorAt s m j := by
    apply sum_lt_sum_of_nonempty (nonempty_Icc.mpr (Nat.sub_le _ _))
    intro j hj
    obtain ⟨hl,hj'⟩ := mem_Icc.mp hj
    rw [errorAt,ite_eq_left (by omega : j < m)]
    exact h j hj' (by omega)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show k+1-(k-d)=d+1 by omega] at hi
  push_cast at hi
  nlinarith only [he,hi,Nat.cast_nonneg (α:=ℝ) d]

theorem uniform_loss {X m d : ℕ} {s : ℝ}
    (hx : 1 ≤ X) (hm : 2*X ≤ m) (hu : m ≤ 8*X) (hs : 1 ≤ s)
    (hb : bill X m s ≤ (d:ℝ)^2) :
    ∀ k < m, loss m k s ≤ (1+2*s+2*(log m)^2)*d := by
  intro k hk
  obtain ⟨j,hj,hjk,hc⟩ := small_near hx hm hu hk hb
  exact coarse_loss hs hj hjk hc

#print axioms uniform_loss
end
end PairWindow.Mean

/- PowersOff.lean -/

/- Window is the prime-window module of the concurrent central-barycenter
session. Its cutoff mean estimate is adapted from lixiang90's
AnalyticNumberTheory-Lean (Apache-2.0). The removal of higher prime powers
here follows that session's Powers.lean, allowing both orders and equality. -/
namespace PairWindow.Mean
open Finset Real
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000

lemma window_as_sum {N m : ℕ} (hm : N < m) :
    Window.truncated N m = ∑ i ∈ Icc (m-N) N, Λ i * Λ (m-i) := by
  have row (i : ℕ) (hi : i ∈ Icc 1 N) :
      (∑ j ∈ Icc 1 N, if i+j=m then Λ i * Λ j else 0) =
      if m-N ≤ i then Λ i * Λ (m-i) else 0 := by
    have := mem_Icc.mp hi
    simp_rw [show ∀ j : ℕ, i+j=m ↔ j=m-i from fun j => by omega]
    rw [sum_ite_eq']
    simp only [mem_Icc,show 1 ≤ m-i by omega,true_and,show m-i ≤ N ↔ m-N ≤ i by omega]
  unfold Window.truncated
  rw [sum_congr rfl row,← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_Icc]
  omega

lemma nonprime_weight {N : ℕ} (hN : 1 ≤ N) :
    (∑ i ∈ Icc 0 N, if i.Prime then 0 else Λ i) ≤ 2 * sqrt N * log N := by
  have eq : (∑ i ∈ Icc 0 N, if i.Prime then 0 else Λ i) =
      Chebyshev.psi N - Chebyshev.theta N := by
    rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,sum_filter,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hp : i.Prime <;> simp [hp,ArithmeticFunction.vonMangoldt_apply_prime]
  rw [eq]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

theorem window_primes {N m : ℕ} (hN : 1 ≤ N) (hm : N < m) :
    |gold m N - Window.truncated N m| ≤ 4*sqrt N*(log N)^2 := by
  let A := Icc (m-N) N
  let H := fun i : ℕ => if i.Prime then 0 else Λ i
  let F (i : ℕ) := Λ i * Λ (m-i)
  have hL := Real.log_natCast_nonneg N
  have hn (i : ℕ) : 0 ≤ H i := by unfold H;split <;> positivity
  have ht : ∑ i ∈ A, H i ≤ 2*sqrt N*log N := by
    have sub : A ⊆ Icc 0 N := Icc_subset_Icc (Nat.zero_le _) le_rfl
    exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hn i)).trans (nonprime_weight hN)
  have hf (i : ℕ) (hi : i∈A) : m-i∈A := by
    have := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have eq : ∑ i ∈ A, H (m-i) = ∑ i ∈ A, H i := by
    refine sum_bij (fun i _ => m-i) hf ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      have := mem_Icc.mp hi
      have := mem_Icc.mp hj
      omega
    intro i hi
    exact ⟨m-i,hf i hi,by have := mem_Icc.mp hi; omega⟩
  have bound (i : ℕ) (hi : i ∈ A) : Λ i ≤ log N := by
    have := mem_Icc.mp hi
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast this.2))
  have hsub : mask m N ⊆ A := fun _ hi => ((mask_iff hm).mp hi).1
  have he : gold m N = ∑ i ∈ mask m N, F i := by
    refine sum_congr rfl ?_
    intro i hi
    obtain ⟨_,ha,hb⟩ := (mask_iff hm).mp hi
    simp [pairCost,F,ArithmeticFunction.vonMangoldt_apply_prime ha,ArithmeticFunction.vonMangoldt_apply_prime hb]
  rw [abs_sub_comm,window_as_sum hm,he]
  change |(∑ i ∈ A, F i) - ∑ i ∈ mask m N, F i| ≤ _
  rw [←sum_sdiff_eq_sub hsub,abs_of_nonneg (sum_nonneg fun i _ => by unfold F; positivity)]
  calc
    _ ≤ ∑ i ∈ A \ mask m N, (H i + H (m-i))*log N := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hbad⟩ := mem_sdiff.mp hi
      by_cases ha : i.Prime
      · have hb : ¬(m-i).Prime := fun h => hbad ((mask_iff hm).mpr ⟨hi,ha,h⟩)
        have he : H (m-i) = Λ (m-i) := ite_eq_right hb
        unfold F
        rw [mul_comm (Λ i)]
        exact mul_le_mul (by rw [←he];exact le_add_of_nonneg_left (hn _)) (bound i hi)
          (by positivity) (add_nonneg (hn _) (hn _))
      · have he : H i = Λ i := ite_eq_right ha
        exact mul_le_mul (by rw [←he];exact le_add_of_nonneg_right (hn _)) (bound _ (hf _ hi))
          (by positivity) (add_nonneg (hn _) (hn _))
    _ ≤ ∑ i ∈ A, (H i + H (m-i))*log N :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ =>
        mul_nonneg (add_nonneg (hn _) (hn _)) hL)
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,eq]
      linarith only [mul_le_mul_of_nonneg_right ht hL]

#print axioms window_primes
#print axioms AnalyticNumberTheory.AdditiveNumberTheory.Window.goldbachBinaryWeighted_mean_isBigO
end
end PairWindow.Mean

/- AnalyticMean.lean -/

namespace PairWindow.Mean
open Finset Filter Real
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2200000

abbrev series := goldbachBinarySingularSeries

lemma slow_growth (c : ℝ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, c*(Real.log N)^j ≤ (N:ℝ)^b := by
  have hcast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ho := (isLittleO_log_rpow_rpow_atTop (j:ℝ) hb).tendsto_div_nhds_zero
  have ht := ((tendsto_const_nhds (x:=c)).mul ho).eventually (gt_mem_nhds (by simp : c*0<1))
  filter_upwards [hcast.eventually ht,eventually_ge_atTop (1:ℕ)] with N h hN
  change c*((Real.log N)^(j:ℝ)/(N:ℝ)^b)<1 at h
  rw [Real.rpow_natCast,←mul_div_assoc,div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)] at h
  exact h.le

lemma point_cost {N m : ℕ} (hN : 1 ≤ N) (hm : N < m) :
    loss m N (series m) ≤ 4*sqrt N*(log N)^2 +
      |Window.truncated N m - series m*(span m N:ℝ)| := by
  unfold loss
  rw [show gold m N - series m*span m N =
      gold m N-Window.truncated N m+(Window.truncated N m-series m*span m N) by ring]
  exact (abs_add_le _ _).trans (add_le_add_left (window_primes hN hm) _)

theorem mean_primes (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      (∑ m ∈ Ioc N (N+N),loss m N (series m)) ≤ D*((N:ℝ)^2/(log N)^A) := by
  obtain ⟨D,hD,he⟩ := (Window.goldbachBinaryWeighted_mean_isBigO A).exists_pos
  refine ⟨1+D,by positivity,?_⟩
  filter_upwards [he,slow_growth 4 (2+A) (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop (2:ℕ)] with N h hc hN
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have h0 : (0:ℝ) < N := by linarith
  have hl := log_pos hn
  rw [← Real.sqrt_eq_rpow,pow_add,←mul_assoc] at hc
  have h1 : (N:ℝ)*(4*sqrt N*(log N)^2) ≤ (N:ℝ)^2/(log N)^A := by
    rw [le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (N:ℝ)*sqrt N)
    have h3 : (N:ℝ)*sqrt N*sqrt N = (N:ℝ)^2 := by rw [mul_assoc,←sq,sq_sqrt h0.le,sq]
    linarith only [h2,h3]
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _),
    Real.norm_of_nonneg (by positivity)] at h
  calc
    _ ≤ ∑ m ∈ Ioc N (N+N), (4*sqrt N*(log N)^2 +
        |Window.truncated N m - series m*(span m N:ℝ)|) :=
      sum_le_sum fun m hm => point_cost (by omega) (mem_Ioc.mp hm).1
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.add_sub_cancel,
        add_mul (1:ℝ) D,one_mul]
      exact add_le_add h1 h

#print axioms mean_primes
end
end PairWindow.Mean

/- TotalCost.lean -/

namespace PairWindow.Mean
open Finset Filter Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

abbrev rows (X : ℕ) := Icc (2*X) (8*X)

lemma per_cut (X j : ℕ) :
    (∑ m ∈ rows X, errorAt (series m) m j) ≤
      ∑ m ∈ Ioc j (j+j),loss m j (series m) := by
  have hh (m : ℕ) :
      errorAt (series m) m j = if m ∈ Ioc j (j+j) then loss m j (series m) else 0 := by
    simp only [errorAt,mem_Ioc]
    split_ifs with h h' h'
    · rfl
    · exact zero_loss _ (by omega)
    · omega
    · rfl
  simp_rw [hh]
  rw [←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun m hm => (mem_filter.mp hm).2)
    (fun m _ _ => abs_nonneg _)

lemma compare_log {X j : ℕ} (A : ℕ) (hx : 2 ≤ X) (hj : j ∈ Icc X (8*X)) :
    (j:ℝ)^2/(log j)^A ≤ (8*(X:ℝ))^2/(log X)^A := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hj
  have hl : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have he := log_pos hl
  have hf := log_le_log (by linarith : 0 < (X:ℝ)) (by exact_mod_cast ha : (X:ℝ) ≤ j)
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _)
    (by positivity) (pow_le_pow_left₀ he.le hf _)

theorem total_cost (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      (∑ m ∈ rows X,bill X m (series m)) ≤ D*((X:ℝ)^3/(log X)^A) := by
  obtain ⟨D,hD,h⟩ := mean_primes A
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨512*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with X hX hx
  have hp : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
  have hn : ((Icc X (8*X)).card:ℝ) ≤ 8*X := by
    rw [Nat.card_Icc]
    exact_mod_cast (show 8*X+1-X ≤ 8*X by omega)
  unfold bill
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ Icc X (8*X),D*((8*(X:ℝ))^2/(log X)^A) := by
      refine sum_le_sum fun j hj => (per_cut X j).trans ?_
      exact (hN j (hX.trans (mem_Icc.mp hj).1)).trans
        (mul_le_mul_of_nonneg_left (compare_log A hx hj) hD.le)
    _ ≤ 8*X*(D*((8*(X:ℝ))^2/(log X)^A)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

#print axioms total_cost
end
end PairWindow.Mean

/- Rare.lean -/

namespace PairWindow.Mean
open Finset Filter Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

def width (X : ℕ) := ⌈(X:ℝ)/(log X)^10⌉₊
def failures (X : ℕ) := (rows X).filter (fun m => (width X:ℝ)^2 < bill X m (series m))

lemma cost_of_failures (X : ℕ) :
    ((failures X).card:ℝ)*((X:ℝ)/(log X)^10)^2 ≤
    ∑ m ∈ rows X, bill X m (series m) := by
  rw [←nsmul_eq_mul,←sum_const]
  calc
    _ ≤ ∑ m ∈ failures X, bill X m (series m) := by
      refine sum_le_sum fun m hm => le_trans ?_ (mem_filter.mp hm).2.le
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => bill_nn _ _ _

theorem rare (e : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ((failures X).card:ℝ)*(log X)^e ≤ D*X := by
  obtain ⟨D,hD,h⟩ := total_cost (e+20)
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with X he hx
  have hl := log_pos (by exact_mod_cast (show 1 < X by omega) : (1:ℝ) < X)
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh := (cost_of_failures X).trans he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (X:ℝ)^2)
  rw [pow_add] at hh
  field_simp at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_right hh (sq_nonneg (X:ℝ))]

#print axioms rare
end
end PairWindow.Mean

/- LargeScale.lean -/

namespace PairWindow.Mean
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

structure Large (X : ℕ) : Prop where
  pos : 2 ≤ X
  huge : 1000000000 ≤ log X
  bounded : (log X)^10 ≤ X
  scale : Scale (log X) (precision (log X)) (tol (log X))

lemma make_scale {L : ℝ} (hl : 1000000000 ≤ L) (hs : 144000000*log L ≤ L) :
    Scale L (precision L) (tol L) := by
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have ht : L ≤ L^3 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)
  refine ⟨by linarith,rfl,by unfold tol; positivity,?_,?_,?_,?_⟩ <;>
    simp only [tol,precision] <;> field_simp <;> linarith

theorem large_eventually : ∀ᶠ X : ℕ in atTop, Large X := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have he := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/144000000))
  filter_upwards [eventually_ge_atTop (2:ℕ),hlog.eventually (eventually_ge_atTop 1000000000),
    hlog.eventually he,slow_growth 1 10 (by norm_num : (0:ℝ)<1)] with X hx hh h hw
  change 1000000000 ≤ log X at hh
  change log (log X)/log X < 1/144000000 at h
  rw [one_mul,rpow_one] at hw
  refine ⟨hx,hh,hw, make_scale hh ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)] at h
  linarith

lemma row_logs {X m : ℕ} (hx : Large X) (hm : m ∈ rows X) :
    log X ≤ log m ∧ log m ≤ log X+3 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have hh := hx.pos
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hq : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨log_le_log hp (by exact_mod_cast (show X ≤ m by omega)),?_⟩
  have he := log_le_log hq (by exact_mod_cast hu : (m:ℝ) ≤ 8*X)
  rw [log_mul (by norm_num) hp.ne',show (8:ℝ) = 2^3 by norm_num,log_pow] at he
  norm_num at he
  linarith [Real.log_two_lt_d9]

lemma width_bounds {X : ℕ} (hx : Large X) :
    (1:ℝ) ≤ width X ∧ (width X:ℝ) ≤ 2*X/(log X)^10 := by
  have hp : 0 < log X := by linarith [hx.huge]
  have h : 1 ≤ (X:ℝ)/(log X)^10 := (one_le_div (by positivity)).mpr hx.bounded
  refine ⟨h.trans (Nat.le_ceil _),?_⟩
  have he : (width X:ℝ) < (X:ℝ)/(log X)^10+1 := Nat.ceil_lt_add_one (by positivity)
  rw [mul_div_assoc]
  linarith

#print axioms large_eventually
end
end PairWindow.Mean

/- Fits.lean -/

namespace PairWindow.Mean
open Finset Filter Real
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma endpoint {X m : ℕ} {s : ℝ} (hx : Large X) (hm : m ∈ rows X) (hs : 1 ≤ s) :
    (log m)^2 ≤ 4*(log X)^2 ∧ (X:ℝ) ≤ s*m := by
  have hl := hx.huge
  have hu := (row_logs hx hm).2
  refine ⟨?_, le_trans ?_ (le_mul_of_one_le_left (by positivity) hs)⟩
  · nlinarith only [pow_le_pow_left₀ (log_natCast_nonneg m)
      (show log m ≤ 2*log X by linarith) 2]
  · exact_mod_cast (show X ≤ m by have := (mem_Icc.mp hm).1; omega)

lemma final_cost {X m : ℕ} {s : ℝ} (hx : Large X) (hm : m ∈ rows X) (hs : 1 ≤ s) :
    2*((1+2*s+2*(log m)^2)*width X)+s ≤ precision (log X)*(s*m) := by
  obtain ⟨ha,_⟩ := endpoint hx hm hs
  obtain ⟨hd,hu⟩ := width_bounds hx
  have hl := hx.huge
  have hp : 0 < log X := by linarith
  have hs' : 0 < s := by linarith
  have h1 : 50 ≤ (log X)^2 := by nlinarith
  have h2 : s ≤ s*(log X)^2 :=
    le_mul_of_one_le_right hs'.le (by linarith)
  have h3 : (log X)^2 ≤ s*(log X)^2 :=
    le_mul_of_one_le_left (sq_nonneg _) hs
  have h4 : 1+2*s+2*(log m)^2 ≤ 12*s*(log X)^2 := by linarith only [ha,h2,h3,hs]
  have h5 : s ≤ s*(log X)^2*width X :=
    h2.trans (le_mul_of_one_le_right (by positivity) hd)
  have h6 : (X:ℝ) ≤ m := by
    exact_mod_cast (show X ≤ m by have := (mem_Icc.mp hm).1;omega)
  calc
    _ ≤ 25*s*(log X)^2*width X := by
      linarith only [h5,mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) (width X))]
    _ ≤ 25*s*(log X)^2*(2*X/(log X)^10) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ precision (log X)*(s*X) := by
      unfold precision
      field_simp
      nlinarith only [h1,mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) X)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hs'.le)
      (rho_pos hx.scale).le

end
end PairWindow.Mean

-- barycenter-average/MiddleMass.lean
namespace BaryAverage
open Finset Filter Real
open PairWindow PairWindow.Mean
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma central_eq (n : ℕ) : parents n = mask n (3*n/4) := by
  change (R n).filter (mid n) = _
  ext p
  rw [mem_filter,mask,mem_filter]
  apply and_congr_right
  intro _
  unfold mid
  omega

lemma mass (n : ℕ) :
    gold n (3*n/4) ≤ ((parents n).card:ℝ)*(log n)^2 := by
  rw [central_eq,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun i hi => cost_bounded (mem_filter.mp hi).1

theorem many_parents {X n : ℕ} (hx : Large X) (hn : n ∈ rows X) (he : Even n)
    (hf : n ∉ failures X) :
    (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 := by
  have hx' := hx.pos
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hs : 1 ≤ series n := one_le_goldbachBinarySingularSeries_of_even he (by omega)
  have hc : bill X n (series n) ≤ (width X:ℝ)^2 :=
    le_of_not_gt (fun h => hf (mem_filter.mpr ⟨hn,h⟩))
  have h1 := (abs_le.mp (uniform_loss (by omega) hl hu hs hc (3*n/4) (by omega))).1
  have h2 := final_cost hx hn hs
  have h3 : precision (log X) ≤ 1 / 100 := (rho_small hx.scale).trans hx.scale.tiny
  have h4 : (n:ℝ) ≤ 2*(span n (3*n/4):ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2*span n (3*n/4)+1 by unfold span; omega)
  have hp : 0 < series n := by linarith
  have h5 : (n:ℝ) ≤ series n*n := le_mul_of_one_le_left (by positivity) hs
  have hg : (n:ℝ) ≤ 4*gold n (3*n/4) := by
    linarith only [h1,h2,h5,hp,
      mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ series n*n),
      mul_le_mul_of_nonneg_left h4 hp.le]
  have h6 : (2:ℝ)*X ≤ n := by exact_mod_cast hl
  have h7 := (endpoint hx hn hs).1
  linarith only [h6,hg,mass n,mul_le_mul_of_nonneg_left h7
    (Nat.cast_nonneg (α:=ℝ) (parents n).card)]

#print axioms many_parents
end
end BaryAverage

-- barycenter-average/SharpRows.lean
namespace BaryAverage
open Finset Filter Real
open PairWindow.Mean
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma thin_rows (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, K*(failures X).card ≤ X := by
  obtain ⟨D,hD,h⟩ := rare 1
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,ht.eventually (eventually_ge_atTop ((K:ℝ)*D))] with X he hl
  change (K:ℝ)*D ≤ log X at hl
  rw [pow_one] at he
  have hh : ((K:ℝ)*(failures X).card)*D ≤ (X:ℝ)*D := by
    linarith only [he,mul_le_mul_of_nonneg_left hl
      (Nat.cast_nonneg (α:=ℝ) (failures X).card)]
  exact_mod_cast (le_of_mul_le_mul_right hh hD)

def block (X : ℕ) :=
  (range (X/30)).image (fun i => 30*(X/15 + 1 + i)+18)

lemma block_card (X : ℕ) : (block X).card = X/30 := by
  rw [block,card_image_of_injective _ (by intro i j h;dsimp at h;omega),card_range]

/-- For a positive proportion of even n there are many central parents and
not even one of them admits an error below two at e=1. -/
theorem positive_obstruction :
    ∀ᶠ X : ℕ in atTop, ∃ F : Finset ℕ, X ≤ 60*F.card ∧
      ∀ n ∈ F, n ∈ Icc (2*X) (4*X) ∧ Even n ∧ n % 30 = 18 ∧
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        (∀ p ∈ parents n, ¬ child n p 1 1) := by
  filter_upwards [thin_rows 120,large_eventually,eventually_ge_atTop (120:ℕ)]
    with X ht hx hu
  refine ⟨block X \ failures X,?_,?_⟩
  · have h : (block X).card ≤ (block X \ failures X).card + (failures X).card :=
      card_le_card_sdiff_add_card
    rw [block_card] at h
    omega
  intro n hn
  obtain ⟨hb,hf⟩ := mem_sdiff.mp hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  rw [mem_range] at hi
  have he : Even (30*(X/15 + 1 + i)+18) := ⟨15*(X/15+1+i)+9,by omega⟩
  have h1 : (30*(X/15 + 1 + i)+18) % 30 = 18 := by omega
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he,h1,
    many_parents hx (mem_Icc.mpr ⟨by omega,by omega⟩) he hf,fun p hp => no_exact h1 hp⟩

#print axioms positive_obstruction
end
end BaryAverage

-- barycenter-gowers/ThirdLower.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Real PairWindow.Mean

def leak (X : ℕ) := (Icc (2*X) (4*X)).filter fun n => (2*n-1).Prime

lemma leak_cost {X : ℕ} (hX : 1 ≤ X) :
    ((leak X).card:ℝ)*(log X) ≤ 8*log 4*X := by
  let f := fun n : ℕ => 2*n-1
  have hf : Set.InjOn f (leak X) := by
    intro a ha b hb h
    have h1 := mem_Icc.mp (mem_filter.mp ha).1
    have h2 := mem_Icc.mp (mem_filter.mp hb).1
    unfold f at h; omega
  have hs : (leak X).image f ⊆ Nat.primesLE (8*X) := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    obtain ⟨hn,hh⟩ := mem_filter.mp hn
    have := mem_Icc.mp hn
    exact Nat.mem_primesLE.mpr ⟨by unfold f;omega,hh⟩
  have ht := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) (8*X))
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ht
  have hu : (∑ p ∈ (leak X).image f, log p) ≤ ∑ p ∈ Nat.primesLE (8*X), log p :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => log_natCast_nonneg _)
  rw [sum_image hf] at hu
  rw [←nsmul_eq_mul,←sum_const]
  refine (sum_le_sum (g:=fun n => log (f n)) ?_).trans (hu.trans ?_)
  · intro n hn
    have := mem_Icc.mp (mem_filter.mp hn).1
    exact log_le_log (by positivity) (by exact_mod_cast (show X ≤ f n by unfold f;omega))
  · push_cast at ht
    linarith only [ht]

theorem leak_rare (k : ℕ) :
    ∀ᶠ X in atTop, k*(leak X).card ≤ X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop ((k:ℝ)*8*log 4),eventually_ge_atTop (1:ℕ)]
    with X hl hX
  change (k:ℝ)*8*log 4 ≤ log X at hl
  have hp : 0 < log (4:ℝ) := log_pos (by norm_num)
  have he := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (leak X).card)).trans
    (leak_cost hX)
  have h : ((k:ℝ)*(leak X).card)*(8*log 4) ≤ X*(8*log 4:ℝ) := by linarith only [he]
  exact_mod_cast le_of_mul_le_mul_right h (by positivity)

def thirds (X : ℕ) := (range (X/3)).image (fun i => 6*(X/3+1+i))

theorem thirds_count (X : ℕ) : (thirds X).card = X/3 := by
  rw [thirds,card_image_of_injective _ (by intro i j hij;dsimp at hij;omega),card_range]

/-- The obstruction occupies asymptotically at least a third of all even rows,
with many actual central parents in each row and none meeting error one at e=1. -/
theorem third_lower (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ F : Finset ℕ, k*X ≤ 3*(k+1)*F.card ∧
      ∀ n ∈ F, n ∈ Icc (2*X) (4*X) ∧ Even n ∧ n % 3 = 0 ∧
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        (∀ p ∈ parents n, ¬ child n p 1 1) := by
  filter_upwards [thin_rows (12*(k+1)),leak_rare (12*(k+1)),large_eventually,
    eventually_ge_atTop (32+12*(k+1))] with X ht hb hx hu
  let F := thirds X \ (failures X ∪ leak X)
  refine ⟨F,?_,?_⟩
  · have hc : X/3 ≤ F.card + ((failures X).card+(leak X).card) := by
      rw [←thirds_count]
      exact le_trans (card_le_card_sdiff_add_card (s:=thirds X) (t:=failures X ∪ leak X))
        (Nat.add_le_add_left (card_union_le _ _) _)
    have h : X ≤ 3*(F.card + ((failures X).card+(leak X).card))+2 := by omega
    linarith only [Nat.mul_le_mul_left (4*(k+1)) h,ht,hb,hu]
  intro n hn
  obtain ⟨hi,hf⟩ := mem_sdiff.mp hn
  obtain ⟨i,hi,hni⟩ := mem_image.mp hi
  rw [mem_range] at hi
  have hm : n ∈ Icc (2*X) (4*X) := mem_Icc.mpr ⟨by omega,by omega⟩
  have he : Even n := Nat.even_iff.mpr (by omega)
  have ht' : n%3 = 0 := by omega
  have hfail : n ∉ failures X := fun h => hf (mem_union_left _ h)
  have hpr : ¬(2*n-1).Prime := fun h => hf (mem_union_right _ (mem_filter.mpr ⟨hm,h⟩))
  exact ⟨hm,he,ht',many_parents hx (mem_Icc.mpr ⟨by omega,by omega⟩) he hfail,
    fun p hp => (near_forced (by omega) ht' hp).2.2 hpr⟩

#print axioms leak_cost
#print axioms third_lower
end
end Barycenter.Spectrum

-- barycenter-gowers/RowLoss.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Real PairWindow.Mean

def misses (X n : ℕ) :=
  (parents n).filter fun p => ¬ AllBands (X/64) 4 (2*log X) p (n-p)

def largeLoss (X a : ℕ) :=
  (Icc (2*X) (4*X)).filter fun n =>
    Even n ∧ n ∉ failures X ∧
    ((parents n).card:ℝ) < ((misses X n).card:ℝ) * (log X)^a

lemma fiber_cover {n : ℕ} {D : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (h : ∀ p ∈ D, p < n ∧ (p,n-p) ∈ E) :
    D.card ≤ (E.filter fun t => t.1+t.2=n).card := by
  let f : ℕ → ℕ × ℕ := fun p => (p,n-p)
  have hf : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  rw [←card_image_of_injective _ hf]
  apply card_le_card
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hl,hi⟩ := h p hp
  exact mem_filter.mpr ⟨hi,show p+(n-p)=n by omega⟩

lemma one_fiber {X n z : ℕ} (h : Scale (2*X) (X/64) 4 z)
    (hh : 4*X < 512*(X/64)) (hn : n ∈ Icc (2*X) (4*X)) :
    (misses X n).card ≤
      ((panel X (X/64) (2*log X)).filter fun t => t.1+t.2=n).card := by
  apply fiber_cover
  intro p hp
  have hp' := mem_filter.mp hp
  have hu := hp'.2
  have hi := mem_filter.mp hp'.1
  have hle := (label_mem.mp hi.1).1
  have he : p+(n-p)=n := by omega
  refine ⟨hle,?_⟩
  by_contra hf
  exact hu (panel_outside (p:=p) (s:=n-p) h hh (by rwa [he]) (by rw [he];exact hi.2) hf)

lemma misses_total {X z : ℕ} (h : Scale (2*X) (X/64) 4 z)
    (hh : 4*X < 512*(X/64)) {W : Finset ℕ} (hw : W ⊆ Icc (2*X) (4*X)) :
    ∑ n ∈ W, (misses X n).card ≤ (panel X (X/64) (2*log X)).card := by
  let E := panel X (X/64) (2*log X)
  let f : ℕ × ℕ → ℕ := fun t => t.1+t.2
  refine le_trans (sum_le_sum (g:=fun n => (E.filter fun t => f t = n).card)
    (fun _ hn => one_fiber h hh (hw hn))) ?_
  rw [sum_card_fiberwise_eq_card_filter E W f]
  exact card_le_card (filter_subset _ _)

lemma largeLoss_cost {X z : ℕ} (h : Scale (2*X) (X/64) 4 z)
    (hh : 4*X < 512*(X/64)) (hx : Large X) (a : ℕ) :
    ((largeLoss X a).card:ℝ)*X ≤
      8*((panel X (X/64) (2*log X)).card:ℝ) * (log X)^(a+2) := by
  have hs := misses_total h hh (show largeLoss X a ⊆ _ from filter_subset _ _)
  have hr : ∑ n ∈ largeLoss X a, ((misses X n).card:ℝ) ≤
      ((panel X (X/64) (2*log X)).card:ℝ) := by exact_mod_cast hs
  have hx' := hx.pos
  have hl : 0 ≤ log X := log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  rw [←nsmul_eq_mul,←sum_const]
  calc
    _ ≤ ∑ n ∈ largeLoss X a, 8*((misses X n).card:ℝ)*(log X)^(a+2) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn,he,hf,hm⟩ := mem_filter.mp hn
      have hn' := mem_Icc.mp hn
      have hp := many_parents (n:=n) hx (mem_Icc.mpr ⟨by omega,by omega⟩) he hf
      rw [pow_add]
      linarith only [hp,mul_le_mul_of_nonneg_right hm.le (sq_nonneg (log X))]
    _ ≤ _ := by
      rw [←sum_mul,←mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num))
        (by positivity)

#print axioms misses_total
#print axioms largeLoss_cost
end
end Barycenter.Spectrum

-- barycenter-gowers/DyadicInput.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Real PairWindow.Mean Barycenter.Uniform

/-- External analytic premise restricted to intervals of comparable length.
The functions compared are prime-only log weights and the finite sieve model. -/
def DyadicUniformity : Prop :=
  ∀ r : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, ∃ δ : ℝ,
    2 ≤ z ∧ z^82 ≤ X/64 ∧ gain z ≤ 2*log X ∧
    0 ≤ δ ∧ δ*(log X)^r ≤ 1 ∧
    ∀ J : ℕ, 2*X ≤ 4*(J-X/64-1) → J ≤ 4*(2*X) →
      small (liftAt theta J (X/64) - liftAt (rough z) J (X/64)) δ

lemma make_input (u : DyadicUniformity) (r : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, ∃ δ : ℝ,
      Scale (2*X) (X/64) 4 z ∧ Input (2*X) (X/64) z (2*log X) δ ∧
      δ*(log X)^r ≤ 1 := by
  filter_upwards [u r,eventually_ge_atTop (256:ℕ)] with X hu hx
  obtain ⟨z,δ,hz,hb,hg,hd,hs,hr⟩ := hu
  refine ⟨z,δ,⟨by omega,by omega,by omega,by decide,by omega,hz,hb⟩,
    ⟨hg,?_,hd,hr⟩,hs⟩
  have hx' : (10:ℝ) ≤ X := by exact_mod_cast (show 10 ≤ X by omega)
  rw [two_mul (log (X:ℝ)),exp_add,exp_log (by linarith : 0 < (X:ℝ))]
  push_cast
  nlinarith

def cPanel : ℝ := 3670016 * 80000 * exp 40 * 8

lemma panel_analytic {X z : ℕ} {δ : ℝ} (h : Scale (2*X) (X/64) 4 z)
    (ha : Input (2*X) (X/64) z (2*log X) δ) {b : ℕ}
    (hs : δ*(log X)^(b+3) ≤ 1) :
    ((panel X (X/64) (2*log X)).card:ℝ) * (log X)^b ≤ cPanel*(X:ℝ)^2 := by
  have hx := h.big
  have hl : 0 ≤ log X := log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hc := mul_le_mul_of_nonneg_right (panel_cost h ha) (pow_nonneg hl b)
  have hh : ((X/64:ℕ):ℝ)^2 ≤ (X:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.div_le_self ..)) _
  have h1 := mul_le_mul_of_nonneg_right hs (show 0 ≤ ((X/64:ℕ):ℝ)^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (le_trans h1 (show 1 * ((X/64:ℕ):ℝ)^2 ≤ (X:ℝ)^2 by rwa [one_mul])) (show 0 ≤ cPanel by
    unfold cPanel; positivity)
  rw [pow_add] at h2
  unfold cost at hc
  unfold cPanel at h2 ⊢
  linarith only [hc,h2]

theorem rare_loss (u : DyadicUniformity) (a b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((largeLoss X a).card:ℝ) * (log X)^b ≤ 8*cPanel*X := by
  filter_upwards [make_input u (a+2+b+3),large_eventually,eventually_ge_atTop (256:ℕ)]
    with X hr hx hh
  obtain ⟨z,δ,h,ha,hs⟩ := hr
  have hl : 0 ≤ log X := log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have h1 := mul_le_mul_of_nonneg_right (largeLoss_cost h (by omega) hx a) (pow_nonneg hl b)
  have h2 := panel_analytic h ha (b:=a+2+b) hs
  rw [pow_add] at h2
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h1,h2]

#print axioms make_input
#print axioms panel_analytic
#print axioms rare_loss
end
end Barycenter.Spectrum

-- barycenter-gowers/ManyRows.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Real PairWindow.Mean

def discard (X a : ℕ) := failures X ∪ largeLoss X a

def abundant (X n p e d : ℕ) :=
  exp (-40) * X < 8192*((choices n p e d).card:ℝ)*(log X)^4

lemma abundant_of_plenty {X n p e d : ℕ} (hx : 128 ≤ X)
    (h : plenty (X/64) (2*log X) (choices n p e d).card) :
    abundant X n p e d := by
  have hh : (X:ℝ) ≤ 128*((X/64:ℕ):ℝ) := by exact_mod_cast (show X ≤ 128*(X/64) by omega)
  unfold abundant
  unfold plenty at h
  linarith only [h,mul_le_mul_of_nonneg_left hh (exp_pos (-40)).le]

lemma abundance_exists {X n p e d : ℕ} (h : abundant X n p e d) :
    child n p e d := by
  apply choice_iff.mp
  by_contra! ht
  have he : (choices n p e d).card = 0 := by omega
  rw [abundant,he,Nat.cast_zero,mul_zero,zero_mul] at h
  exact not_lt_of_ge (by positivity) h

lemma row_outside {X n a : ℕ} (hx : Large X) (hl : 128 ≤ X)
    (hn : n ∈ Icc (2*X) (4*X)) (he : Even n) (hf : n ∉ discard X a) :
    (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
    ((misses X n).card:ℝ)*(log X)^a ≤ (parents n).card ∧
    ∀ p ∈ parents n, p ∉ misses X n →
      AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
      abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
      (n%3 = 0 → (choices n p 1 1).card ≤ 1) := by
  have hm := mem_Icc.mp hn
  have h1 : n ∉ failures X := fun h => hf (mem_union_left _ h)
  have h2 : n ∉ largeLoss X a := fun h => hf (mem_union_right _ h)
  refine ⟨many_parents hx (mem_Icc.mpr ⟨by omega,by omega⟩) he h1,?_,?_⟩
  · exact le_of_not_gt (fun hg => h2 (mem_filter.mpr ⟨hn,he,h1,hg⟩))
  intro p hp ht
  have ha : AllBands (X/64) 4 (2*log X) p (n-p) :=
    of_not_not (fun h => ht (mem_filter.mpr ⟨hp,h⟩))
  obtain ⟨h0,h1,h2,h3⟩ := typical_parent (by omega) hp ha
  exact ⟨ha,abundant_of_plenty hl h0,abundant_of_plenty hl h1,
    fun h => abundant_of_plenty hl (h2 h),h3⟩

theorem discard_bound (u : DyadicUniformity) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ((discard X a).card:ℝ)*(log X)^b ≤ D*X := by
  obtain ⟨D,hD,hd⟩ := PairWindow.Mean.rare b
  have hc : 0 < cPanel := by unfold cPanel;positivity
  refine ⟨D+8*cPanel,by positivity,?_⟩
  filter_upwards [hd,rare_loss u a b,eventually_ge_atTop (1:ℕ)] with X he hs hx
  have hl := log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  have ht : ((discard X a).card:ℝ) ≤
      ((failures X).card:ℝ)+((largeLoss X a).card:ℝ) := by exact_mod_cast card_union_le _ _
  linarith only [he,hs,mul_le_mul_of_nonneg_right ht (pow_nonneg hl b)]

theorem quantitative_rows (u : DyadicUniformity) (a b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ)*(log X)^b ≤ D*X ∧
      ∀ n ∈ Icc (2*X) (4*X), Even n → n ∉ E →
        (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2 ∧
        ∃ T ⊆ parents n, (T.card:ℝ)*(log X)^a ≤ (parents n).card ∧
          ∀ p ∈ parents n, p ∉ T →
            AllBands (X/64) 4 (2*log X) p (n-p) ∧ abundant X n p 0 0 ∧
            abundant X n p 1 2 ∧ (n%3 ≠ 0 → abundant X n p 1 0) ∧
            (n%3 = 0 → (choices n p 1 1).card ≤ 1) := by
  obtain ⟨D,hD,hd⟩ := discard_bound u a b
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,large_eventually,eventually_ge_atTop (128:ℕ)] with X he hx hl
  refine ⟨discard X a,he,?_⟩
  intro n hn hn' hf
  have hr := row_outside hx hl hn hn' hf
  exact ⟨hr.1,misses X n,filter_subset _ _,hr.2⟩

#print axioms row_outside
#print axioms quantitative_rows
end
end Barycenter.Spectrum

-- barycenter-gowers/Obstruction.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Real PairWindow.Mean

def evens (X : ℕ) := (Icc (2*X) (4*X)).filter Even

def triples (X : ℕ) := (evens X).filter fun n => n%3=0

def obstructed (X : ℕ) := (evens X).filter fun n =>
  (parents n).Nonempty ∧ ∀ p ∈ parents n, ¬child n p 1 1

lemma count_evens (X : ℕ) : (evens X).card = X+1 := by
  have he : evens X = (Icc X (2*X)).image (fun i => 2*i) := by
    ext n
    simp only [evens,mem_filter,mem_Icc,Nat.even_iff,mem_image]
    exact ⟨fun _ => ⟨n/2,by omega,by omega⟩,by rintro ⟨i,hi,he⟩;omega⟩
  rw [he,card_image_of_injective _ (by intro i j h;dsimp at h;omega),Nat.card_Icc]
  omega

lemma count_triples (X : ℕ) :
    X ≤ 3*(triples X).card + 2 ∧ 3*(triples X).card ≤ X+6 := by
  have hlo : thirds X ⊆ triples X := by
    intro n hn
    obtain ⟨i,hi,he⟩ := mem_image.mp hn
    rw [mem_range] at hi
    simp only [triples,evens,mem_filter,mem_Icc,Nat.even_iff]
    omega
  have hhi : triples X ⊆ (Icc (X/3) (2*X/3)).image (fun i => 6*i) := by
    intro n hn
    simp only [triples,evens,mem_filter,mem_Icc,Nat.even_iff] at hn
    exact mem_image.mpr ⟨n/6,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  have ha := card_le_card hlo
  have hb := (card_le_card hhi).trans card_image_le
  rw [thirds_count] at ha
  rw [Nat.card_Icc] at hb
  omega

lemma parents_exist {X n : ℕ} (hx : 0 < X)
    (h : (X:ℝ) ≤ 8*((parents n).card:ℝ)*(log X)^2) : (parents n).Nonempty := by
  apply card_pos.mp
  by_contra! hu
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  rw [show (parents n).card=0 by omega,Nat.cast_zero,mul_zero,zero_mul] at h
  exact not_le.mpr hp h

theorem lower_obstruction {X : ℕ} (hx : Large X) (hl : 128 ≤ X) :
    triples X ⊆ obstructed X ∪ (failures X ∪ leak X) := by
  intro n hn
  obtain ⟨hn,h3⟩ := mem_filter.mp hn
  obtain ⟨hi,he⟩ := mem_filter.mp hn
  rw [mem_union,mem_union]
  by_cases hf : n ∈ failures X
  · exact Or.inr (Or.inl hf)
  by_cases hp : (2*n-1).Prime
  · exact Or.inr (Or.inr (mem_filter.mpr ⟨hi,hp⟩))
  have hh := mem_Icc.mp hi
  have hm := many_parents (n:=n) hx (mem_Icc.mpr ⟨by omega,by omega⟩) he hf
  exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩,parents_exist (by omega) hm,
    fun p h => (near_forced (by omega) h3 h).2.2 hp⟩)

theorem upper_obstruction {X : ℕ} (hx : Large X) (hl : 128 ≤ X) (hg : 2 ≤ log X) :
    obstructed X ⊆ triples X ∪ discard X 1 := by
  intro n hn
  obtain ⟨hn,hp,ht⟩ := mem_filter.mp hn
  rw [mem_union]
  by_cases h3 : n%3=0
  · exact Or.inl (mem_filter.mpr ⟨hn,h3⟩)
  right
  by_contra hf
  obtain ⟨hi,he⟩ := mem_filter.mp hn
  obtain ⟨_,hv,hu⟩ := row_outside hx hl hi he hf
  have heq : parents n ⊆ misses X n := by
    intro p hh
    by_contra ht'
    have h0 := (hu p hh ht').2.2.2.1 h3
    have hm := abundance_exists h0
    have hs : choices n p 1 0 ⊆ choices n p 1 1 := by
      intro t hh
      obtain ⟨hh,h1,h2,h3⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨hh,h1,h2,h3.trans (by decide)⟩
    exact ht p hh (choice_iff.mp (lt_of_lt_of_le (choice_iff.mpr hm) (card_le_card hs)))
  have h1 : ((parents n).card:ℝ) ≤ (misses X n).card := by exact_mod_cast card_le_card heq
  have h2 : 0 < ((parents n).card:ℝ) := by exact_mod_cast card_pos.mpr hp
  rw [pow_one] at hv
  linarith only [h1,h2,hv,mul_le_mul_of_nonneg_left hg
    (Nat.cast_nonneg (α:=ℝ) (misses X n).card)]

#print axioms count_evens
#print axioms count_triples
#print axioms lower_obstruction
#print axioms upper_obstruction
end
end Barycenter.Spectrum

-- barycenter-gowers/OneThird.lean
namespace Barycenter.Spectrum
open Finset Filter BaryAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open Real PairWindow.Mean
open scoped Topology

lemma obstruction_sandwich {X : ℕ} (hx : Large X) (hl : 128 ≤ X) (hg : 2 ≤ log X) :
    (evens X).card ≤ 3*(obstructed X).card + 3*(discard X 1).card + 3*(leak X).card + 3 ∧
    3*(obstructed X).card ≤ (evens X).card + 3*(discard X 1).card + 5 := by
  have h1 := (card_le_card (lower_obstruction hx hl)).trans (card_union_le _ _)
  have h2 := (card_le_card (upper_obstruction hx hl hg)).trans (card_union_le _ _)
  have h3 := card_union_le (failures X) (leak X)
  have h4 : (failures X).card ≤ (discard X 1).card :=
    card_le_card (subset_union_left)
  have h5 := count_triples X
  rw [count_evens]
  omega

theorem obstruction_error (u : DyadicUniformity) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      |3*((obstructed X).card:ℝ)-((evens X).card:ℝ)| * log X ≤ C*X := by
  obtain ⟨D,hD,hd⟩ := discard_bound u 1 1
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h4 : 0 < log (4:ℝ) := log_pos (by norm_num)
  refine ⟨3*D+24*log 4+5,by positivity,?_⟩
  filter_upwards [hd,large_eventually,eventually_ge_atTop (128:ℕ),ht.eventually_ge_atTop 2]
    with X he hx hl hg
  change 2 ≤ log X at hg
  obtain ⟨ha,hb⟩ := obstruction_sandwich hx hl hg
  have ha' : ((evens X).card:ℝ) ≤
      3*((obstructed X).card:ℝ)+3*((discard X 1).card:ℝ)+3*((leak X).card:ℝ)+3 := by
    exact_mod_cast ha
  have hb' : 3*((obstructed X).card:ℝ) ≤
      ((evens X).card:ℝ)+3*((discard X 1).card:ℝ)+5 := by exact_mod_cast hb
  have h0 : 0 ≤ log X := by linarith
  have hL := leak_cost (X:=X) (by omega)
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hmax := log_le_sub_one_of_pos hp
  rw [pow_one] at he
  rw [←abs_of_nonneg h0,←abs_mul]
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ha' h0,hL,he,hmax,h0]
  · linarith only [mul_le_mul_of_nonneg_right hb' h0,he,hmax,mul_pos h4 hp]

lemma ratio_estimate {c d X : ℕ} {C ε : ℝ} (hc : d=X+1) (hX : 0 < X)
    (he : 0 < ε) (hl : 0 < log X) (ht : C/ε < log X)
    (h : |3*(c:ℝ)-(d:ℝ)| * log X ≤ C*X) :
    |(c:ℝ)/d - 1/3| < ε := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast hX
  have hd : (X:ℝ) < d := by exact_mod_cast (show X < d by omega)
  have hd' : 0 < (d:ℝ) := hp.trans hd
  have hk := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp ht) hp
  have hu : |3*(c:ℝ)-(d:ℝ)| < ε * X := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [h,hk]
  rw [show (c:ℝ)/d-1/3 = (3*(c:ℝ)-d)/(3*d) by field_simp,abs_div,
    abs_of_pos (by positivity : 0 < 3*(d:ℝ))]
  exact (div_lt_iff₀ (by positivity)).mpr (hu.trans (mul_lt_mul_of_pos_left
    (by linarith only [hd,hd']) he))

theorem one_third (u : DyadicUniformity) :
    Tendsto (fun X : ℕ => ((obstructed X).card:ℝ) / (evens X).card) atTop (𝓝 (1/3)) := by
  obtain ⟨C,hC,hs⟩ := obstruction_error u
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hs,ht.eventually (eventually_gt_atTop (C/ε)),eventually_ge_atTop (1:ℕ)]
    with X h hl hx
  change C/ε < log X at hl
  rw [Real.dist_eq]
  exact ratio_estimate (count_evens X) hx he ((div_pos hC he).trans hl) hl h

#print axioms obstruction_error
#print axioms one_third
end
end Barycenter.Spectrum
