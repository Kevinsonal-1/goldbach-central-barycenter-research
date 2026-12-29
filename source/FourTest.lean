-- Uses the consolidated JointOverlap module.
import JointOverlap
import AnalyticNumberTheory.PrimeDistribution.Chebyshev
/- Four zero tests on the same six-dimensional box. Generated from the general
   proof blocks of the eighteen-condition estimate, with four tests instead. -/
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

abbrev SetP := Finset ℕ
abbrev Local := ∀ p : ℕ, Vec p → ℝ

def valid (P : SetP) := ∀ p∈P, p.Prime ∧ 18 ≤ p
def level (P : SetP) := ∏ p∈P,p
def coefficient (P : SetP) : ℝ := 4^P.card
def charge (P : SetP) : ℝ := ∏ p∈P,4/(p:ℝ)
def variance (p : ℕ) : ℝ := ((p:ℝ) - 1)/(4*(p:ℝ)^2)
def wave (f : Local) (P : SetP) (x : Point) := ∏ p∈P, f p (residue p x)

structure Centered (f : Local) : Prop where
  bounded : ∀ p : ℕ, p.Prime → 18 ≤ p → ∀ v : Vec p, |f p v| ≤ 1
  mean : ∀ (p : ℕ) [Fact p.Prime],18 ≤ p → ∑ v,f p v = 0
  second : ∀ (p : ℕ) [Fact p.Prime],18 ≤ p → ∑ v,(f p v)^2 = (p:ℝ)^6 * variance p

variable {P S T : SetP} {f : Local}
lemma valid.sub (hp : valid P) (hs : S ⊆ P) : valid S := fun i hi => hp i (hs hi)

lemma level_pos (hs : valid S) : 0 < level S :=
  prod_pos fun p hp => (hs p hp).1.pos
lemma level_dvd (hp : p∈S) : p∣level S := dvd_prod_of_mem _ hp
lemma level_factors (hs : valid S) : (level S).primeFactors = S :=
  Nat.primeFactors_prod (fun p hp => (hs p hp).1)
lemma level_ndvd (hs : valid S) (hp : p.Prime) (hn : p∉S) : ¬ p∣level S := by
  intro hd
  have hh := Nat.mem_primeFactors.mpr ⟨hp,hd,(level_pos hs).ne'⟩
  rw [level_factors hs] at hh
  exact hn hh

lemma coefficient_le (hs : valid S) : coefficient S ≤ (level S:ℝ) := by
  unfold coefficient level
  have hh : (4:ℕ)^S.card ≤ ∏ p∈S,p := by
    rw [← prod_const]
    exact Finset.prod_le_prod fun i hi => (by decide : 4 ≤ 18).trans (hs i hi).2
  exact_mod_cast hh

lemma level_card (hs : valid S) : S.card ≤ level S := by
  have hu : S ⊆ Icc 1 (level S) := by
    intro i hi
    exact mem_Icc.mpr ⟨(hs i hi).1.pos,Nat.le_of_dvd (level_pos hs) (level_dvd hi)⟩
  simpa using card_le_card hu

lemma wave_abs (hf : Centered f) (hs : valid S) (x : Point) : |wave f S x| ≤ 1 := by
  rw [wave,abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi =>
    hf.bounded i (hs i hi).1 (hs i hi).2 _)).trans_eq prod_const_one

lemma wave_per (hd : level S ∣ d) : Period d (wave f S) := by
  intro x q v
  refine prod_congr rfl fun i hi => ?_
  rw [residue_dvd (dvd_trans (level_dvd hi) hd)]

lemma prod_per {A B : Point → ℝ} (ha : Period d A) (hb : Period d B) :
    Period d (fun x => A x*B x) := by
  intro x q v
  dsimp only
  rw [ha x q v,hb x q v]

lemma cancel {p : ℕ} (hf : Centered f) (hs : valid S) (ht : valid T)
    (hp : p.Prime) (ha : 18 ≤ p) (hb : p∉S) (hc : p∉T)
    (hl : level S*level T*p ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,wave f (insert p S) x*wave f T x ≤ rim N R := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : ¬p∣level S*level T :=
    fun h => (hp.dvd_mul.mp h).elim (level_ndvd hs hp hb) (level_ndvd ht hp hc)
  let A := fun x => wave f S x * wave f T x
  have hA : Period (level S*level T) A :=
    prod_per (wave_per (dvd_mul_right _ _)) (wave_per (dvd_mul_left _ _))
  have hB (x : Point) : |A x| ≤ 1 := by
    unfold A
    rw [abs_mul]
    exact (mul_le_mul (wave_abs hf hs _) (wave_abs hf ht _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have he : ∑ v,f p v = (p:ℝ)^6 * 0 := by rw [hf.mean p ha,mul_zero]
  have hu := average_out hd hA hB (hf.bounded p hp ha) he hl hr
  rw [zero_mul,zero_add] at hu
  refine le_trans ?_ hu
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  unfold A wave
  rw [prod_insert hb]
  ring

#print axioms cancel
end
end Barycenter.Quartet
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local}

lemma variance_bounds (hp : 18 ≤ p) :
    0 ≤ variance p ∧ variance p ≤ 1 ∧ (4:ℝ)^2 * variance p ≤ 4/(p:ℝ) := by
  have hh : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have ht : 0 < (p:ℝ) := by linarith
  unfold variance
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  field_simp
  linarith

lemma squares (hf : Centered f) (hs : valid S) (hl : level S ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,(wave f S x)^2 ≤
      (N:ℝ)^6 * (∏ p∈S,variance p) + (S.card:ℝ) * rim N R := by
  induction S using Finset.induction_on with
  | empty => simp [wave,block_count]
  | @insert p S hp ih =>
    obtain ⟨hp',ha⟩ := hs p (mem_insert_self _ _)
    let _ : Fact p.Prime := ⟨hp'⟩
    have hs' := hs.sub (subset_insert _ _)
    have h₁ : level S * p ≤ R := by simpa only [level,prod_insert hp,mul_comm p] using hl
    have h₂ : level S ≤ R := (Nat.le_mul_of_pos_right _ hp'.pos).trans h₁
    have h₃ := ih hs' h₂
    let A := fun x => (wave f S x)^2
    have hper : Period (level S) A := by
      intro x q v
      unfold A
      rw [wave_per (dvd_refl (level S)) x q v]
    have hb (x : Point) : |A x| ≤ 1 := by
      rw [show A x=(wave f S x)^2 from rfl,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (wave_abs hf hs' _)
    have hg (v : Vec p) : |(f p v)^2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hf.bounded p hp' ha _)
    have he := average_out (level_ndvd hs' hp' hp) hper hb hg (hf.second p ha) h₁ hr
    have hh : ∑ x∈block N,(wave f (insert p S) x)^2 =
        ∑ x∈block N,A x * (f p (residue p x))^2 := by
      refine sum_congr rfl fun x _ => ?_
      unfold A wave
      rw [prod_insert hp,mul_pow,mul_comm]
    rw [hh,prod_insert hp,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    have hv := variance_bounds ha
    refine he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h₃ hv.1) _).trans ?_)
    have ht := mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (rim_pos N R)) hv.2.1
    linarith only [ht]

lemma distinct_one (hf : Centered f) (hs : valid S) (ht : valid T)
    (hne : ¬ S ⊆ T) (hl : level S * level T ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,wave f S x * wave f T x ≤ rim N R := by
  obtain ⟨p,hp,hn⟩ := not_subset.mp hne
  have he : level S = p * level (S.erase p) := (mul_prod_erase S (fun i => i) hp).symm
  have hl' : level (S.erase p) * level T * p ≤ R := by
    rw [mul_comm _ p,← mul_assoc,← he]
    exact hl
  have hu := cancel hf (hs.sub (erase_subset _ _)) ht (hs p hp).1
    (hs p hp).2 (notMem_erase _ _) hn hl' hr
  rwa [insert_erase hp] at hu

lemma distinct (hf : Centered f) (hs : valid S) (ht : valid T)
    (hne : S ≠ T) (hl : level S * level T ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,wave f S x * wave f T x ≤ rim N R := by
  by_cases hx : S ⊆ T
  · have hy : ¬ T ⊆ S := fun h => hne (Subset.antisymm hx h)
    rw [mul_comm] at hl
    simpa only [mul_comm (wave f S _) (wave f T _)] using distinct_one hf ht hs hy hl hr
  exact distinct_one hf hs ht hx hl hr

#print axioms squares
#print axioms distinct
end
end Barycenter.Quartet
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local}

def tested (P : SetP) (D : ℕ) := P.powerset.filter fun S => level S ≤ D
def gain (P : SetP) (D : ℕ) := ∑ S∈tested P D,charge S
def score (f : Local) (P : SetP) (D : ℕ) (x : Point) :=
  ∑ S∈tested P D,coefficient S * wave f S x
def survives (f : Local) (P : SetP) (x : Point) :=
  ∀ p∈P, f p (residue p x) = 1/(p:ℝ)
def spill (N D : ℕ) := (D:ℝ)^3 * rim N (D^2)
variable {D : ℕ}

lemma tested_info (hp : valid P) (hs : S∈tested P D) : valid S ∧ level S ≤ D :=
  ⟨hp.sub (mem_powerset.mp (mem_filter.mp hs).1),(mem_filter.mp hs).2⟩
lemma tested_count (hp : valid P) (D : ℕ) : (tested P D).card ≤ D := by
  have hh : Set.MapsTo level (tested P D) (Icc 1 D) := by
    intro S hs
    have h := tested_info hp hs
    exact mem_Icc.mpr ⟨level_pos h.1,h.2⟩
  have hi : Set.InjOn level (tested P D) := by
    intro S hS T hT he
    rw [← level_factors (tested_info hp hS).1,he,level_factors (tested_info hp hT).1]
  simpa using card_le_card_of_injOn level hh hi

lemma charge_pos (S : SetP) : 0 ≤ charge S := prod_nonneg fun _ _ => by positivity
lemma coef_pos (S : SetP) : 0 ≤ coefficient S := by unfold coefficient; positivity

lemma exact_score {x : Point} (h : survives f P x) (D : ℕ) :
    score f P D x = gain P D := by
  refine sum_congr rfl fun S hs => ?_
  have hh := mem_powerset.mp (mem_filter.mp hs).1
  rw [coefficient,← prod_const,wave,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [h i (hh hi),← mul_div_assoc,mul_one]

lemma local_cost (hs : valid S) :
    coefficient S ^ 2 * (∏ p∈S,variance p) ≤ charge S := by
  rw [coefficient,← prod_const,← prod_pow,← prod_mul_distrib]
  exact prod_le_prod₀ (fun p hp => mul_nonneg (sq_nonneg _) (variance_bounds (hs p hp).2).1)
    (fun p hp => (variance_bounds (hs p hp).2).2.2)

lemma one_pair (hf : Centered f) (hp : valid P)
    (hs : S∈tested P D) (ht : T∈tested P D) (hD : 1 ≤ D) (hn : D^2 ≤ N) :
    ∑ x∈block N, coefficient S * wave f S x * (coefficient T * wave f T x) ≤
      (if S=T then (N:ℝ)^6 * charge S else 0) + spill N D := by
  obtain ⟨hs',hsD⟩ := tested_info hp hs
  obtain ⟨ht',htD⟩ := tested_info hp ht
  have cs := (coefficient_le hs').trans (Nat.cast_le.mpr hsD)
  have ct := (coefficient_le ht').trans (Nat.cast_le.mpr htD)
  have hc := coef_pos S
  have hd := coef_pos T
  have hz := rim_pos N (D^2)
  have hu : coefficient S * coefficient T ≤ (D:ℝ)^2 :=
    (mul_le_mul cs ct hd (Nat.cast_nonneg _)).trans_eq (sq _).symm
  simp_rw [mul_mul_mul_comm (coefficient S) _ (coefficient T),← mul_sum]
  by_cases he : S=T
  · subst T
    simp only [ite_true,← sq]
    have hq := squares hf hs' (hsD.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) hn
    refine (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (local_cost hs') (by positivity)
    have hl : (S.card:ℝ) ≤ D := by exact_mod_cast (level_card hs').trans hsD
    rw [← mul_assoc,spill,pow_succ (D:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hc cs _)
      hl (Nat.cast_nonneg _) (by positivity)) hz
  rw [ite_eq_right he, zero_add,spill]
  have hR : level S * level T ≤ D^2 := by rw [sq];exact Nat.mul_le_mul hsD htD
  refine (mul_le_mul_of_nonneg_left (distinct hf hs' ht' he hR hn) (mul_nonneg hc hd)).trans ?_
  exact mul_le_mul_of_nonneg_right (hu.trans (pow_le_pow_right₀
    (by exact_mod_cast hD) (by decide : 2 ≤ 3))) hz

#print axioms one_pair
end
end Barycenter.Quartet
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local} {D : ℕ}

lemma gain_one (P : SetP) (hD : 1 ≤ D) : 1 ≤ gain P D := by
  have hh : (∅ : SetP) ∈ tested P D := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simpa [level] using hD⟩
  exact (show (1:ℝ)=charge ∅ by simp [charge]).trans_le
    (single_le_sum (f:=charge) (fun _ _ => charge_pos _) hh)

lemma total_cost (hf : Centered f) (hp : valid P) (hD : 1 ≤ D) (hn : D^2 ≤ N) :
    ∑ x∈block N,(score f P D x)^2 ≤ (N:ℝ)^6 * gain P D + 6000*(D:ℝ)^7*N^5 := by
  have hh := sum_le_sum fun S hs => sum_le_sum fun T ht => one_pair hf hp hs ht hD hn
  have he (S : SetP) (hs : S∈tested P D) :
      ∑ T∈tested P D, ((if S=T then (N:ℝ)^6 * charge S else 0) + spill N D) =
      (N:ℝ)^6 * charge S + (tested P D).card * spill N D := by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hs,sum_const,nsmul_eq_mul]
  simp only [score,sq,sum_mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext S
    rw [sum_comm]
  refine hh.trans ?_
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← mul_assoc
    ((tested P D).card:ℝ),← sq]
  refine add_le_add le_rfl ?_
  have ht : ((tested P D).card:ℝ) ≤ D := by exact_mod_cast tested_count hp D
  have hv : 0 ≤ spill N D := mul_nonneg (by positivity) (rim_pos _ _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2) hv).trans_eq ?_
  rw [spill,rim,Nat.cast_pow]
  ring

theorem sieve_count {U : Finset Point} (hf : Centered f) (hp : valid P)
    (hD : 1 ≤ D) (hn : D^2 ≤ N) (hc : 6000*D^7 ≤ N)
    (hu : U ⊆ block N) (hs : ∀ x∈U,survives f P x) :
    U.card * gain P D ≤ 2*(N:ℝ)^6 := by
  have hg := gain_one P hD
  have he : U.card * (gain P D)^2 ≤ (N:ℝ)^6 * gain P D + 6000*(D:ℝ)^7*N^5 := by
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans
      (total_cost hf hp hD hn))
    rw [← nsmul_eq_mul,← sum_const]
    exact le_of_eq (sum_congr rfl fun x hx => by rw [exact_score (hs x hx)])
  have ht : 6000*(D:ℝ)^7*N^5 ≤ (N:ℝ)^6 := by
    rw [pow_succ' (N:ℝ) 5]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0<gain P D by linarith)
  linarith only [he,ht,mul_le_mul_of_nonneg_left hg (show (0:ℝ)≤ (N:ℝ)^6 by positivity)]

#print axioms sieve_count
end
end Barycenter.Quartet
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {D : ℕ}
def whole (P : SetP) := ∑ S∈P.powerset,charge S
def expense (P : SetP) := ∑ S∈P.powerset,charge S * log (level S)
def meanLog (P : SetP) := ∑ p∈P,log p / p

lemma whole_product (P : SetP) :
    whole P = ∏ p∈P,(1+4/(p:ℝ)) := by rw [prod_one_add];rfl
lemma whole_pos (P : SetP) : 0 < whole P := by
  rw [whole_product]
  exact prod_pos fun _ _ => by positivity
lemma meanLog_pos (P : SetP) : 0 ≤ meanLog P :=
  sum_nonneg fun _ _ => div_nonneg (log_natCast_nonneg _) (by positivity)

lemma expense_bound (hp : valid P) :
    expense P ≤ whole P * (4 * meanLog P) := by
  induction P using Finset.induction_on with
  | empty => simp [expense,level,meanLog]
  | @insert p P h ih =>
    have hs := hp.sub (subset_insert _ _)
    have hh := (hp p (mem_insert_self _ _)).1.pos
    have ht (S : SetP) (hS : S∈P.powerset) :
        charge (insert p S)*log (level (insert p S)) =
        4/(p:ℝ) * (log p * charge S + charge S * log (level S)) := by
      have hn : p∉S := fun h₁ => h (mem_powerset.mp hS h₁)
      have hl := level_pos (hs.sub (mem_powerset.mp hS))
      have he : level (insert p S) = p*level S := prod_insert hn
      rw [he,Nat.cast_mul,log_mul (by positivity) (by positivity),charge,prod_insert hn]
      unfold charge
      ring
    have he : expense (insert p P) =
        (1+4/(p:ℝ))*expense P + 4/(p:ℝ) * (log p * whole P) := by
      rw [expense,sum_powerset_insert h,sum_congr rfl ht,← mul_sum,sum_add_distrib,← mul_sum]
      unfold expense whole
      ring
    have hm : meanLog (insert p P) = log p/p + meanLog P := sum_insert h
    have hw : whole (insert p P) = (1+4/(p:ℝ))*whole P := by
      rw [whole_product,prod_insert h,whole_product]
    have hx := mul_le_mul_of_nonneg_left (ih hs) (show 0 ≤ 1+4/(p:ℝ) by positivity)
    rw [he,hm,hw]
    have hw' := whole_pos P
    have hl := log_natCast_nonneg p
    have hv : 0 ≤ 4/(p:ℝ)*(4/(p:ℝ))*(log p*whole P) := by positivity
    simp only [div_eq_mul_inv] at hx hv ⊢
    linarith only [hx,hv]

lemma clip_gain (hp : valid P) (hd : 1 < D)
    (h : 8*meanLog P ≤ log D) : whole P ≤ 2 * gain P D := by
  have hh (S : SetP) (_ : S∈P.powerset) :
      charge S * log D ≤ (if level S ≤ D then charge S else 0) * log D +
        charge S * log (level S) := by
    by_cases hl : level S ≤ D
    · rw [ite_eq_left hl]
      exact le_add_of_nonneg_right (mul_nonneg (charge_pos _) (log_natCast_nonneg _))
    rw [ite_eq_right hl,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.mpr (le_of_not_ge hl))) (charge_pos _)
  have he := sum_le_sum hh
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_filter] at he
  change whole P * log D ≤ gain P D * log D + expense P at he
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hd : (1:ℝ)<D))
  linarith only [he,expense_bound hp,mul_le_mul_of_nonneg_left h (whole_pos P).le]

#print axioms clip_gain
end
end Barycenter.Quartet
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open AnalyticNumberTheory.PrimeDistribution

def sievers (z : ℕ) := z.primesLE \ (17:ℕ).primesLE
lemma sievers_valid (z : ℕ) : valid (sievers z) := by
  intro p hp
  obtain ⟨hp,ha⟩ := mem_sdiff.mp hp
  have hh := (Nat.mem_primesLE.mp hp).2
  exact ⟨hh,Nat.lt_of_not_ge (fun h => ha (Nat.mem_primesLE.mpr ⟨h,hh⟩))⟩

lemma small_expense : ∀ᶠ z : ℕ in atTop, 8*meanLog (sievers z) ≤ log ((z^72:ℕ):ℝ) := by
  have hu := mertens_first_theorem_tendsto.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu.eventually_lt_const (show (1:ℝ)<2 by norm_num),eventually_ge_atTop (2:ℕ)]
    with z h hz
  change (∑ p∈Nat.primesLE ⌊(z:ℝ)⌋₊,log p / p)/ log z < 2 at h
  rw [Nat.floor_natCast,div_lt_iff₀ (log_pos (by exact_mod_cast (show 1<z by omega) : (1:ℝ)<z))] at h
  have hs : meanLog (sievers z) ≤ ∑ p∈Nat.primesLE z,log p / p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ =>
      div_nonneg (log_natCast_nonneg _) (by positivity)
  rw [Nat.cast_pow,log_pow]
  push_cast
  linarith [log_natCast_nonneg z]

lemma single_log (p : ℕ) :
    4*(p:ℝ)⁻¹ - 16*((p:ℝ)^2)⁻¹ ≤ log (1+4/(p:ℝ)) := by
  let a := 4/(p:ℝ)
  have h₀ : 0 ≤ a := by unfold a;positivity
  have ht : 0 < 1+a := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ht)
  rw [show 4*(p:ℝ)⁻¹ - 16*((p:ℝ)^2)⁻¹ = a-a^2 by unfold a;ring]
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ ht]
  nlinarith [show 0 ≤ a^3 by positivity]

def tailSum := ∑' p : ℕ, ((p:ℝ)^2)⁻¹
def startCost := ∑ p∈(17:ℕ).primesLE, (p:ℝ)⁻¹
def logLoss := 4*(startCost + 2*mertensOneBound - meisselMertensConstant) + 16*tailSum

lemma whole_log (hz : 17 ≤ z) (hl : 1 ≤ log z) :
    4*log (log z) - logLoss ≤ log (whole (sievers z)) := by
  have hs := Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)
  have hh : ∑ p∈sievers z,((p:ℝ)^2)⁻¹ ≤ tailSum :=
    hs.sum_le_tsum (sievers z) (fun i _ => by positivity)
  have ht := (abs_le.mp (abs_mertens_two_sub_le (by exact_mod_cast (show 2 ≤ z by omega) :
      (2:ℝ) ≤ z))).1
  rw [Nat.floor_natCast] at ht
  have hk := div_le_self (by have := mertensOneBound_pos; positivity : 0 ≤ 2*mertensOneBound) hl
  have hi : ∑ p∈sievers z,(p:ℝ)⁻¹ = (∑ p∈z.primesLE,(p:ℝ)⁻¹) - startCost :=
    sum_sdiff_eq_sub (Nat.primesLE_mono hz)
  have he := sum_le_sum (s:=sievers z) (fun p _ => single_log p)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,hi] at he
  rw [whole_product,log_prod (fun p _ => by positivity)]
  unfold logLoss
  linarith only [he,hh,ht,hk]

theorem gain_bound : ∀ᶠ z : ℕ in atTop,
    (log z)^4 ≤ exp logLoss * (2*gain (sievers z) (z^72)) := by
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small_expense,hu.eventually_ge_atTop 1,eventually_ge_atTop (17:ℕ)]
    with z h hl hz
  change 1 ≤ log z at hl
  have hp : 0 < log z := by linarith
  have he : 4*log (log z) ≤ logLoss + log (whole (sievers z)) :=
    by linarith only [whole_log hz hl]
  have hh := Real.exp_le_exp.mpr he
  rw [exp_add,exp_log (whole_pos _),← show ((4:ℕ):ℝ)=4 by norm_num,
      exp_nat_mul,exp_log hp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (clip_gain (sievers_valid z) (one_lt_pow₀ (by omega) (by decide : 72 ≠ 0)) h) (exp_pos _).le)

#print axioms gain_bound
end
end Barycenter.Quartet
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


lemma root_pick (M : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, M ≤ z ∧ 6000 ≤ z ∧ z^600 ≤ t ∧ t < (z+1)^600 := by
  let V := M + 6000
  filter_upwards [eventually_ge_atTop (V^600)] with t ht
  have hv : 6000 ≤ V := by unfold V; omega
  have hex : ∃ i : ℕ, t < (i+V)^600 := by
    refine ⟨t, (by omega : t<t+V).trans_le ?_⟩
    exact Nat.le_self_pow (by decide) _
  have he := Nat.find_spec hex
  have hh : ∀ j < Nat.find hex, ¬ t < (j+V)^600 := fun j hj => Nat.find_min hex hj
  change t < (Nat.find hex+V)^600 at he
  generalize Nat.find hex = i at he hh
  cases i with
  | zero => rw [zero_add] at he;exact False.elim (he.not_ge ht)
  | succ i =>
    rw [show i+1+V=i+V+1 by omega] at he
    have ha : V ≤ i+V := Nat.le_add_left _ _
    exact ⟨i+V,(Nat.le_add_right M 6000).trans ha,hv.trans ha,le_of_not_gt (hh i (Nat.lt_succ_self i)),he⟩

def major := (1200:ℝ)^4 * exp logLoss * 4 * 48^6

lemma major_pos : 0 < major := by unfold major; positivity

theorem system_bound :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, 6000 ≤ z ∧ z ≤ t ∧
      ∀ {f : Local} {U : Finset Point}, Centered f → U ⊆ block (48*t) →
      (∀ x∈U,survives f (sievers z) x) →
      U.card * (log t)^4 ≤ major * (t:ℝ)^6 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp gain_bound
  filter_upwards [root_pick M] with t ht
  obtain ⟨z,hz,hb,hl,hu⟩ := ht
  have h0 : 0 < z := by omega
  have hzt : z ≤ t := (Nat.le_self_pow (by decide : 600 ≠ 0) _).trans hl
  have ht : 0 < t := h0.trans_le hzt
  have hh : 6000*(z^72)^7 ≤ 48*t := by
    refine le_trans ?_ (hl.trans (show t ≤ 48*t by omega))
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right h0 (by decide)
  have hq : (z^72)^2 ≤ 48*t := by
    refine (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 7)).trans ?_
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<6000)).trans hh
  have hlog : log t ≤ 1200 * log z := by
    have hs : (t:ℝ) ≤ (z:ℝ)^1200 := by
      have he : t ≤ z^1200 := by
        rw [show 1200=2*600 from rfl,pow_mul]
        exact hu.le.trans (Nat.pow_le_pow_left (by nlinarith : z+1 ≤ z^2) _)
      exact_mod_cast he
    have hv := log_le_log (by positivity) hs
    rwa [log_pow,show ((1200:ℕ):ℝ) = 1200 by norm_num] at hv
  refine ⟨z,hb,hzt,?_⟩
  intro f U hf hu hs
  have hc := sieve_count hf (sievers_valid z) (one_le_pow₀ (n:=72) h0) hq hh hu hs
  have hw := hM z hz
  have he := (pow_le_pow_left₀ (log_natCast_nonneg t) hlog 4).trans
    ((mul_pow (1200:ℝ) (log z) 4).le.trans
      (mul_le_mul_of_nonneg_left hw (by positivity)))
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) U.card)).trans ?_
  push_cast at hc
  unfold major
  have hE : 0 ≤ 2*1200^4*exp logLoss := by positivity
  linarith only [mul_le_mul_of_nonneg_left hc hE]

#print axioms system_bound
end
end Barycenter.Quartet
