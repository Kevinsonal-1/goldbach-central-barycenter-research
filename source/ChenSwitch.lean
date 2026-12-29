-- A finite switching inequality with three prime weights.
-- Partial result. Compile ChenSieve first.
import ChenSieve

-- ChenDetect
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}

def band (z w : ℕ) := w.primesLE \ z.primesLE
def tripleProduct (z w n : ℕ) :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ z < p ∧ p ≤ w ∧ w < q ∧ q ≤ r ∧ n=p*q*r

lemma cut3 (xs : List ℕ) (h : 2 < xs.length) :
    ∃ p q r : ℕ, ∃ tail : List ℕ,xs=p::q::r::tail := by
  rcases xs with _|⟨p,_|⟨q,_|⟨r,tail⟩⟩⟩
  all_goals first | exact ⟨p,q,r,tail,rfl⟩ | simp at h

lemma detect (hu : Rough z.primesLE n) (hw : n < w^3) (hn : 2 < n.primeFactorsList.length) :
    (∃ p∈band z w,p*p ∣ n) ∨
    (∃ p∈band z w, ∃ q∈band z w,p≠q ∧ p∣n ∧ q∣n) ∨
    (∃ p∈band z w,p∣n) ∧ tripleProduct z w n := by
  obtain ⟨p,q,r,xs,he⟩ := cut3 _ hn
  have hp : p∈n.primeFactorsList := by simp [he]
  have hq : q∈n.primeFactorsList := by simp [he]
  have hr : r∈n.primeFactorsList := by simp [he]
  have pp := Nat.prime_of_mem_primeFactorsList hp
  have pq := Nat.prime_of_mem_primeFactorsList hq
  have pr := Nat.prime_of_mem_primeFactorsList hr
  have dp := Nat.dvd_of_mem_primeFactorsList hp
  have dq := Nat.dvd_of_mem_primeFactorsList hq
  have ho := (Nat.primeFactorsList_sorted n).pairwise
  rw [he,List.pairwise_cons] at ho
  have h₁ := ho.1 q (by simp)
  have h₂ := (List.pairwise_cons.mp ho.2).1 r (by simp)
  have h₃ : ∀ a∈xs, r≤a := (List.pairwise_cons.mp (List.pairwise_cons.mp ho.2).2).1
  have zn := hu.1
  have hf := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  rw [he,List.prod_cons,List.prod_cons,List.prod_cons,← mul_assoc q,← mul_assoc p] at hf
  have hl : p*(q*r) ≤ n := Nat.le_of_dvd (by omega) ⟨xs.prod,hf.symm⟩
  have hw' : p ≤ w := by
    by_contra! hv
    apply hw.not_ge
    refine le_trans ?_ hl
    rw [pow_succ' w 2,sq]
    exact Nat.mul_le_mul hv.le (Nat.mul_le_mul (hv.le.trans h₁) ((hv.le.trans h₁).trans h₂))
  have bp : p∈band z w := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hw',pp⟩,fun h => hu.2 p h dp⟩
  by_cases hqw : q ≤ w
  · by_cases heq : p=q
    · subst q
      refine Or.inl ⟨p,bp,r*xs.prod,?_⟩
      rw [← hf]
      ring
    have bq : q∈band z w := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hqw,pq⟩,fun h => hu.2 q h dq⟩
    exact Or.inr (Or.inl ⟨p,bp,q,bq,heq,dp,dq⟩)
  refine Or.inr (Or.inr ⟨⟨p,bp,dp⟩,p,q,r,pp,pq,pr,?_,hw',lt_of_not_ge hqw,h₂,?_⟩)
  · exact lt_of_not_ge fun h => hu.2 p (Nat.mem_primesLE.mpr ⟨h,pp⟩) dp
  rcases xs with _|⟨a,ys⟩
  · rw [← hf,List.prod_nil];ring
  have ha := h₃ a (by simp)
  have hh : q*(r*a) ∣ n := by
    refine ⟨p*ys.prod,?_⟩
    rw [← hf,List.prod_cons]
    ring
  exfalso
  apply hw.not_ge
  refine le_trans ?_ (Nat.le_of_dvd (by omega) hh)
  rw [pow_succ' w 2,sq]
  exact Nat.mul_le_mul (le_of_not_ge hqw) (Nat.mul_le_mul
    ((le_of_not_ge hqw).trans h₂) (((le_of_not_ge hqw).trans h₂).trans ha))
end
end Barycenter.Chen

-- ChenDefect
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}

variable {t A : ℕ}
def Pass2 (m y z : ℕ) := ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧
  q+r=y ∧ Rough z.primesLE (m-r) ∧ (m-r).primeFactorsList.length ≤ 2

lemma two_test {S : SetN} (P : ℕ → Prop) (p q : ℕ) (hp : p∈S) (hq : q∈S) (hn : p≠q)
    (hu : P p) (hv : P q) : 2 ≤ ∑ l∈S, test (P l) := by
  have hs : ({p,q} : SetN) ⊆ S := insert_subset hp (singleton_subset_iff.mpr hq)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => test_pos _))
  rw [sum_insert (by simp [hn]),sum_singleton,test,test,ite_eq_left hu,ite_eq_left hv]
  norm_num

lemma defect (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (ht : 20*t < w^3) (hn : ¬Pass2 m y z)
    (he : i≠y/2) (hf : trueW A m y i ≠ 0) (hh : validHit y (m+i) z.primesLE ∅) :
    (2:ℝ) ≤ (∑ p∈band z w,test (validHit y (m+i) z.primesLE {p})) +
      2*(∑ p∈band z w,test (validHit y (m+i) ∅ {p*p})) + test (tripleProduct z w (m-(y-i))) := by
  obtain ⟨_,hm,hy,hc,_,_,hr,hl⟩ := inside h hi
  have hd (p : ℕ) (hp : p ∣ m-(y-i)) : m+i ≡ y [MOD p] :=
    ((Nat.modEq_iff_dvd' (by omega : y ≤ m+i)).mpr
      (by rwa [show m+i-y=m-(y-i) by omega])).symm
  have hv (p : ℕ) (hp : p ∣ m-(y-i)) : validHit y (m+i) z.primesLE {p} := ⟨hh.1,by simp [hd p hp]⟩
  have hu : Rough z.primesLE (m-(y-i)) := ⟨hl,fun p hp hv => hh.1 p hp (hd p hv)⟩
  have hlo : 2 < (m-(y-i)).primeFactorsList.length := by
    by_contra! hs
    apply hn
    unfold trueW at hf
    obtain ⟨ha,h₃⟩ := mul_ne_zero_iff.mp hf
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    exact ⟨i,y-i,⟨hm,prime_of_weight (norm_ne_zero_iff.mp h₁),
      prime_of_weight (norm_ne_zero_iff.mp h₂)⟩,hr,prime_of_weight (norm_ne_zero_iff.mp h₃),
        by omega,hc,by omega,hu,hs⟩
  have ht' := ((Nat.sub_le m (y-i)).trans h.2.2.1).trans_lt ht
  have hs := mul_nonneg (by norm_num : (0:ℝ)≤2)
    (sum_nonneg (s:=band z w) (fun p _ => test_pos (validHit y (m+i) ∅ {p*p})))
  rcases detect hu ht' hlo with ⟨p,hp,hd'⟩|⟨p,hp,q,hq,hne,dp,dq⟩|⟨⟨p,hp,dp⟩,htt⟩
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (sum_nonneg fun _ _ => test_pos _) ?_)
      (test_pos _)
    have h₀ : validHit y (m+i) ∅ {p*p} := by simp [validHit,hd _ hd']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun l => test (validHit y (m+i) ∅ {l*l})) (fun _ _ => test_pos _) hp) (by norm_num : (0:ℝ)≤2))
    rw [test,ite_eq_left h₀,mul_one]
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (two_test _ p q hp hq hne (hv p dp) (hv q dq)) hs) (test_pos _)
  have hw := single_le_sum (f:=fun l => test (validHit y (m+i) z.primesLE {l}))
    (fun _ _ => test_pos _) hp
  rw [test,ite_eq_left (hv p dp)] at hw
  rw [show test (tripleProduct z w (m-(y-i)))=1 from ite_eq_left htt]
  linarith only [hw,hs]
end
end Barycenter.Chen

-- ChenRow
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}

variable {t A : ℕ}
def defectSum (u t m y A z w : ℕ) :=
  ∑ i∈Triple.segment t u,trueW A m y i*test (tripleProduct z w (m-(y-i)))

def repeats (X : Mass) (z w : ℕ) := ∑ p∈band z w,X.val ∅ {p*p}

theorem row_bound (h : Triple.box t u m y) (ht : 20*t < w^3) (hn : ¬Pass2 m y z)
    (A : ℕ) : signed (trueMass u t m y A) z.primesLE (band z w) ≤
      2*scaleFactor t + 2*repeats (trueMass u t m y A) z w + defectSum u t m y A z w := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ t by have := h.1;omega) : (1:ℝ) ≤ t)
  have hn' : 0 ≤ scaleFactor t := by unfold scaleFactor;positivity
  have hd : (∑ i∈Triple.segment t u,if i=y/2 then 2*scaleFactor t else 0) ≤ 2*scaleFactor t := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  refine le_trans ?_ (add_le_add_left (add_le_add_left hd _) _)
  simp only [signed,repeats,trueMass,measured,empty_union,defectSum]
  conv_lhs =>
    rhs
    rw [sum_comm]
  conv_rhs =>
    lhs
    rhs
    rhs
    rw [sum_comm]
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum,← mul_sum]
  have hh' : 0 ≤ trueW A m y i := by unfold trueW;positivity
  have hpos (S : SetN) (f : ℕ → ℕ) : 0 ≤ trueW A m y i *
      ∑ l∈band z w,test (validHit y (m+i) S {f l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => test_pos _)
  have ha := hpos z.primesLE id
  have hb := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hpos ∅ (fun l => l*l))
  have hc := mul_nonneg hh' (test_pos (tripleProduct z w (m-(y-i))))
  by_cases hh : validHit y (m+i) z.primesLE ∅
  · rw [show test (validHit y (m+i) z.primesLE ∅)=1 from ite_eq_left hh,mul_one]
    split
    next =>
      refine (sub_le_self _ ha).trans (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hb) hc)
      obtain ⟨h₁,_,_,_,h₂,h₃,_⟩ := inside h hi
      have hs := psmall h.1 A
      unfold trueW scaleFactor
      rw [pow_succ,pow_two]
      exact mul_le_mul (mul_le_mul (hs _ h₁) (hs _ h₂) (norm_nonneg _) (by positivity))
        (hs _ h₃) (norm_nonneg _) (by positivity)
    next he =>
      by_cases hf : trueW A m y i=0
      · simp [hf]
      have hδ := mul_le_mul_of_nonneg_left (defect h hi ht hn he hf hh) hh'
      linarith only [hδ]
  rw [show test (validHit y (m+i) z.primesLE ∅)=0 from ite_eq_right hh,mul_zero,mul_zero]
  exact (sub_nonpos.mpr ha).trans (add_nonneg (add_nonneg (by split <;> positivity) hb) hc)
end
end Barycenter.Chen

-- ChenBoard
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}

lemma board_bound (h : Board t u F) (ht : 20*t < w^3)
    (hn : ∀ x∈F,¬Pass2 x.1 x.2 z) (A : ℕ) (hb : b ≤ z) :
    signed ((boardPlane h A).thin b.primesLE) (z.primesLE \ b.primesLE) (band z w) ≤
      (F.card:ℝ)*(2*scaleFactor t)+2*repeats (boardPlane h A).raw z w+
        ∑ x∈F,defectSum u t x.1 x.2 A z w := by
  have hh := sum_le_sum (s:=F) fun x hx => row_bound (h x hx).1 ht (hn x hx) A
  simp only [signed,repeats,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  conv_lhs at hh =>
    rhs
    rw [sum_comm]
  conv_rhs at hh =>
    lhs
    rhs
    rhs
    rw [sum_comm]
  simp only [signed,repeats,split_any,union_sdiff_of_subset (Nat.primesLE_mono hb),full_any]
  rw [mul_left_comm (F.card:ℝ) 2]
  exact hh

lemma square_bound {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}
    (h : Bound J X Y Z) (hz : 16 ≤ z) :
    repeats J.raw z w ≤ 3*(N:ℝ)^3*(X*Y*Z)/(z:ℝ) := by
  have hp : 0 ≤ X*Y*Z := mul_nonneg (mul_nonneg h.x h.y) h.z
  have h₁ (l : ℕ) (hl : l∈band z w) := (Nat.mem_primesLE.mp (mem_sdiff.mp hl).1).2
  have h₂ (l : ℕ) (hl : l∈band z w) : z < l :=
    lt_of_not_ge fun hv => (mem_sdiff.mp hl).2 (Nat.mem_primesLE.mpr ⟨hv,h₁ l hl⟩)
  have hv : 14 ≤ z/2*2 := by omega
  have hs := Sifting.square_sum (band z w) hv (by omega) h₁
    (fun i hi => by have := h₂ i hi;omega)
  rw [← Rat.cast_le (K:=ℝ)] at hs
  push_cast at hs
  have he : ∑ l∈band z w, 1/((l:ℝ)*l) ≤ 1/(z:ℝ) := by
    refine hs.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    exact_mod_cast (show z ≤ 2*(z/2*2) by omega)
  refine (sum_le_sum (s:=band z w) (fun l hl => force_d h (Nat.mul_pos (h₁ l hl).pos
    (h₁ l hl).pos))).trans ?_
  simp only [Nat.cast_mul]
  simpa only [mul_sum,← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left he (show 0 ≤ 3*(N:ℝ)^3*(X*Y*Z) by positivity)
end
end Barycenter.Chen

-- ChenPlane
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}

def flip (t : ℕ) (x : PairNat) : PairNat := (50*t+x.1-x.2,x.2)
def swA (t : ℕ) (F : Finset PairNat) (j k : ℕ) := test ((j,k)∈F.image (flip t))
def swB (t u A : ℕ) (i k : ℕ) :=
  let q := edgeN t-i
  if q∈Triple.segment t u ∧ k-q ∈ whole t then ‖pwgt A q‖*‖pwgt A (k-q)‖ else 0
def swC (t z w : ℕ) (i j : ℕ) := test (tripleProduct z w (j+(edgeN t-i)-50*t))

lemma flip_mem (h : Board t u F) : F.image (flip t) ⊆ pairs (edgeN t) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have hh := (h v hv).1
  unfold Triple.box at hh
  simp only [flip,pairs,mem_product,mem_range,edgeN]
  omega

lemma flip_inj (h : Board t u F) : Set.InjOn (flip t) F := by
  intro x hx y hy he
  have h₁ := (h x hx).1
  have h₂ := (h y hy).1
  unfold Triple.box at h₁ h₂
  simp only [flip,Prod.mk.injEq] at he
  apply Prod.ext <;> omega

lemma sw_early (h : Board t u F) (A z w : ℕ) (x : Index) (hv : value x ≤ 150*t) :
    density (swA t F) (swB t u A) (swC t z w) x = 0 := by
  obtain ⟨⟨j,k⟩,i⟩ := x
  change i+j+k ≤ 150*t at hv
  by_cases h₁ : (j,k)∈F.image (flip t)
  · obtain ⟨v,hv',he⟩ := mem_image.mp h₁
    by_cases h₂ : edgeN t-i∈Triple.segment t u
    · have hh := (h v hv').1
      have hu := inside hh h₂
      unfold Triple.box at hh
      simp only [flip,Prod.mk.injEq] at he
      unfold edgeN at hu
      omega
    simp [density,swB,h₂]
  simp [density,swA,test,h₁]

def switched (h : Board t u F) (A z w : ℕ) : Plane (edgeN t) (150*t) where
  A := swA t F
  B := swB t u A
  C := swC t z w
  pos := by
    intro x _
    unfold density swA swB swC test
    dsimp only
    split_ifs <;> positivity
  early := fun x _ => sw_early h A z w x

lemma sw_bound (h : Board t u F) (ht : 16 ≤ t) (hu : u ≤ 12*t) (A z w : ℕ) :
    Bound (switched h A z w) 1 ((4*log t)^2) 1 := by
  have he := psmall ht A
  refine ⟨by norm_num,sq_nonneg _,by norm_num,?_,?_,?_⟩
  · intro j _ k _
    change |swA _ _ _ _| ≤ 1
    unfold swA test
    split <;> simp
  · intro i _ k _
    change |swB _ _ _ _ _| ≤ _
    simp only [swB]
    split
    next h =>
      have := mem_Ioc.mp h.1
      rw [abs_of_nonneg (by positivity),sq]
      exact mul_le_mul (he _ (mem_Icc.mpr ⟨by omega,by omega⟩)) (he _ h.2) (norm_nonneg _) (by positivity)
    rw [abs_zero];positivity
  intro i _ j _
  change |swC _ _ _ _ _| ≤ 1
  unfold swC test
  split <;> simp
end
end Barycenter.Chen

-- ChenReflect
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}

def swRow (t u m y A z w : ℕ) (P : SetN) :=
  ∑ i∈Triple.segment t u,
    (‖pwgt A i‖*‖pwgt A (y-i)‖ * test (tripleProduct z w (m-(y-i)))) *
    test (validHit 0 (m-i) P ∅)

lemma sw_identity (h : Board t u F) (A z w : ℕ) (P : SetN)
    {x : PairNat} (hx : x∈F) :
    ∑ i∈range (edgeN t),
      density (swA t F) (swB t u A) (swC t z w) (flip t x,i) *
        test (validHit (150*t) (value (flip t x,i)) P ∅) =
      swRow t u x.1 x.2 A z w P := by
  obtain ⟨m,y⟩ := x
  have hh : Triple.box t u m y := (h _ hx).1
  let g := fun q : ℕ => edgeN t-q
  have hb (q : ℕ) (hq : q∈Triple.segment t u) : 0 < q ∧ q < edgeN t := by
    have := mem_Ioc.mp hq
    unfold Triple.box at hh
    unfold edgeN
    omega
  have hs : (Triple.segment t u).image g ⊆ range (edgeN t) := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    have := hb q hq
    rw [mem_range]
    unfold g
    omega
  have hinj : Set.InjOn g (Triple.segment t u) := by
    intro q hq q' hq' he
    have h₁ := hb q hq
    have h₂ := hb q' hq'
    unfold g at he
    omega
  have ha : swA t F (50*t+m-y) y=1 :=
    ite_eq_left (show (50*t+m-y,y)∈F.image (flip t) from mem_image_of_mem _ hx)
  rw [← sum_subset hs]
  · rw [sum_image hinj]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨_,hm,hy,_,_,h₂,_⟩ := inside hh hq
    have h₀ := hb q hq
    have hv : value (flip t (m,y),g q) = 150*t+(m-q) := by
      change g q+(50*t+m-y)+y = _
      unfold Triple.box at hh
      unfold g edgeN
      unfold edgeN at h₀
      omega
    have hp (l : ℕ) : 150*t+(m-q) ≡ 150*t [MOD l] ↔ m-q ≡ 0 [MOD l] := by
      constructor
      · intro h'
        exact Nat.ModEq.add_left_cancel' (150*t) (by simpa using h')
      intro h'
      simpa using h'.add_left (150*t)
    have he : edgeN t-g q=q := Nat.sub_sub_self h₀.2.le
    have hc : 50*t+m-y+q-50*t=m-(y-q) := by unfold Triple.box at hh;omega
    simp only [density,flip,ha,swB,swC,he,hq,h₂,and_self,ite_true,one_mul,hc,
      show value ((50*t+m-y,y),g q)=150*t+(m-q) from hv,validHit,hp]
  intro i hi hn
  have hi' := mem_range.mp hi
  have hg : edgeN t-i ∉ Triple.segment t u := fun h' =>
    hn (mem_image.mpr ⟨_,h',Nat.sub_sub_self hi'.le⟩)
  simp [density,swB,hg]

lemma sw_full (h : Board t u F) (A z w : ℕ) (P : SetN) :
    (switched h A z w).raw.val P ∅ = ∑ x∈F,swRow t u x.1 x.2 A z w P := by
  simp only [Plane.raw,switched,measured,prism,empty_union,sum_product]
  rw [← sum_subset (flip_mem h)]
  · rw [sum_image (flip_inj h)]
    exact sum_congr rfl (fun x hx => sw_identity h A z w P hx)
  intro x _ hx
  simp [density,swA,test,hx]
end
end Barycenter.Chen

-- ChenPrice
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}

def price (A t : ℕ) := localDensity A.primesLE * log (20*(t:ℝ))

lemma price_pos (h : 16 ≤ t) (A : ℕ) : 0 ≤ price A t := by
  apply mul_nonneg (real_density _)
  apply log_nonneg
  have ht : (16:ℝ) ≤ t := by exact_mod_cast h
  linarith

lemma bulk (h : Triple.box t u m y) (hi : i∈Triple.segment t u) {P : SetN}
    (hp : P ⊆ t.primesLE) (A : ℕ) :
    ‖pwgt A (m-i)‖ ≤ price A t * test (validHit 0 (m-i) P ∅) := by
  have he : t < m-i := by
    have := mem_Ioc.mp hi
    unfold Triple.box at h
    omega
  have hn := price_pos h.1 A
  by_cases hs : (m-i).Prime
  · have hv : validHit 0 (m-i) P ∅ := by
      refine ⟨fun l hl hd => ?_,by simp⟩
      obtain ⟨hu,h₁⟩ := Nat.mem_primesLE.mp (hp hl)
      have h₂ := (Nat.dvd_prime hs).mp (Nat.modEq_zero_iff_dvd.mp hd)
      exact h₂.elim h₁.ne_one (fun hh => by omega)
    rw [pwgt,primeOnly,ite_eq_left hs,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (real_density _),
      abs_of_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ m-i by omega))),
      test,ite_eq_left hv,mul_one,price]
    exact mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast hs.pos)
      (by exact_mod_cast (Nat.sub_le m i).trans h.2.2.1)) (real_density _)
  rw [pwgt,primeOnly,ite_eq_right hs,mul_zero,norm_zero]
  exact mul_nonneg hn (test_pos _)

lemma sw_line (h : Triple.box t u m y) {P : SetN} (hp : P ⊆ t.primesLE) (A z w : ℕ) :
    defectSum u t m y A z w ≤ price A t * swRow t u m y A z w P := by
  unfold defectSum swRow
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have ht := test_pos (tripleProduct z w (m-(y-i)))
  have hh := mul_le_mul_of_nonneg_left (bulk h hi hp A)
    (show 0 ≤ ‖pwgt A i‖*‖pwgt A (y-i)‖ * test (tripleProduct z w (m-(y-i))) by positivity)
  unfold trueW
  linarith only [hh]

theorem sw_total (h : Board t u F) {P : SetN} (hp : P ⊆ t.primesLE) (A z w : ℕ) :
    ∑ x∈F,defectSum u t x.1 x.2 A z w ≤ price A t * (switched h A z w).raw.val P ∅ := by
  rw [sw_full,mul_sum]
  exact sum_le_sum fun x hx => sw_line (h x hx).1 hp A z w
end
end Barycenter.Chen

-- ChenTotal
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}

variable {V D : ℕ} {κ σ ρ : ℝ}

lemma band_pure (b z : ℕ) : Triple.pure (band b z) :=
  fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2

lemma consecutive (b z w : ℕ) : Disjoint (band b z) (band z w) :=
  disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1

lemma sw_thin (h : Board t u F) (A z w : ℕ) (hb : b ≤ V) :
    (switched h A z w).raw.val V.primesLE ∅ =
    ((switched h A z w).thin b.primesLE).val (band b V) ∅ := by
  simp only [Plane.raw,Plane.thin,measured,empty_union,band,
    union_sdiff_of_subset (Nat.primesLE_mono hb)]

def sq_loss (t z : ℕ) := 3*(edgeN t:ℝ)^3*(1*(4*log t)^2*(4*log t))/(z:ℝ)
def score (z w : ℕ) (s : ℝ) (f : ℕ → ℝ) :=
  2*(1-down s) - ∑ p∈band z w,(1+up (f p))/(p:ℝ)

theorem switch_bound (h : Board t u F) (ht : 16 ≤ t) (hu : u ≤ 12*t)
    (hx : 20*t < w^3) (hn : ∀ x∈F,¬Pass2 x.1 x.2 z)
    (A : ℕ) (hz : 16 ≤ z) (hb : b ≤ z) (hv : b ≤ V) (hv' : V ≤ t)
    (hκ : 0 < κ) (hD : 0 < D)
    (hc : capacity κ (band b z)) (hr : room κ σ D (band b z) ∅)
    (f : ℕ → ℝ) (hf : ∀ p∈band z w,1 ≤ f p ∧ room κ (f p) D (band b z) {p})
    (hc' : capacity κ (band b V)) (hr' : room κ ρ D (band b V) ∅) (hρ : 1 ≤ ρ) :
    let X := (boardPlane h A).thin b.primesLE
    let Y := (switched h A z w).thin b.primesLE
    main X (band b z)*score z w σ f ≤
      (F.card:ℝ)*(2*scaleFactor t) + 2*sq_loss t z +
      price A t * (errTotal Y (band b V) D + main Y (band b V)*(1+up ρ)) +
      3*errTotal X (band b z ∪ band z w) D := by
  let X := (boardPlane h A).thin b.primesLE
  let Y := (switched h A z w).thin b.primesLE
  have hh := main_bound X hκ hD (band_pure _ _) hc hr (band_pure _ _) (consecutive b z w) f hf
  have hh' := upper_empty Y hκ hD (band_pure _ _) hc' hr' hρ
  have hs := sw_total h (Nat.primesLE_mono hv') A z w
  rw [sw_thin h A z w hv] at hs
  have h₁ := hs.trans (mul_le_mul_of_nonneg_left hh' (price_pos ht _))
  have h₂ := square_bound (w:=w) (Combine.bounded h ht hu A) hz
  exact hh.trans (add_le_add_left ((board_bound h hx hn A hb).trans
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) _) h₁)) _)
end
end Barycenter.Chen
#print axioms Barycenter.Chen.detect
#print axioms Barycenter.Chen.defect
#print axioms Barycenter.Chen.row_bound
#print axioms Barycenter.Chen.board_bound
#print axioms Barycenter.Chen.square_bound
#print axioms Barycenter.Chen.sw_bound
#print axioms Barycenter.Chen.sw_full
#print axioms Barycenter.Chen.sw_total
#print axioms Barycenter.Chen.switch_bound
