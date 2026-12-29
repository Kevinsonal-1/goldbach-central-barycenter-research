-- Partial theorem on the number of prime factors of the fourth term.
import Fourth5
namespace Barycenter.Five
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def Range3 (R : ℕ) : Prop := ∀ {S : Finset (Finset ℕ)} {z N : ℕ} {B D : Finset ℕ → ℕ},
    nice R z S B D → 0 < z → 16 ≤ R → z^2*R^2 ≤ N →
    ∀ {c : Finset ℕ → ℝ}, (∀ T∈S, |c T| ≤ 1) → ∀ H : ℕ,
    |cubeMass N (sieveFn S B D c H)|/(N:ℝ)^6 ≤
      (256/z)*(Real.exp 4352*(log R)^256)
def Input3 : Prop := ∀ᶠ R : ℕ in atTop, Range3 R

theorem weighted_square3 {N R z : ℕ} {A B C : ℕ → ℕ → ℝ} {X Y Z : ℝ}
    (ha : uniform N A X) (hb : uniform N B Y) (hc : uniform N C Z)
    {S : Finset (Finset ℕ)} {b d : Finset ℕ → ℕ} (h : nice R z S b d)
    (hz : 0 < z) (hR : 16 ≤ R) (hs : z^2*R^2 ≤ N) (heff : Range3 R)
    {c : Finset ℕ → ℝ} (hl : ∀ T∈S, |c T| ≤ 1) (H : ℕ) :
    corr N A B C (sieveFn S b d c H) ^ 8 ≤
      (N:ℝ)^24*(X*Y*Z)^8*(256*Real.exp 4352)*(log R)^256/z := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hs
  have hh := (div_le_iff₀ (by positivity : 0<(N:ℝ)^6)).mp (heff h hz hR hs hl H)
  refine (box_bound ha hb hc _).trans ?_
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh)
    (by positivity)).trans_eq (by ring)
theorem total_square3 {N R z : ℕ} {A B C : ℕ → ℕ → ℝ} {X Y Z : ℝ}
    (ha : uniform N A X) (hb : uniform N B Y) (hc : uniform N C Z)
    {S : Finset (Finset ℕ)} {b d : Finset ℕ → ℕ} (h : nice R z S b d)
    (hz : 0 < z) (hR : 16 ≤ R) (hs : z^2*R^2 ≤ N) (heff : Range3 R) (H : ℕ) :
    (∑ T∈S, |discrepancy N A B C H (b T) (d T)|) ^ 8 ≤
      (N:ℝ)^24*(X*Y*Z)^8*(256*Real.exp 4352)*(log R)^256/z := by
  let c := fun T => if 0 ≤ discrepancy N A B C H (b T) (d T) then (1:ℝ) else -1
  have hl (T : Finset ℕ) (_ : T∈S) : |c T| ≤ 1 := by unfold c; split <;> simp
  have he (T : Finset ℕ) : c T * discrepancy N A B C H (b T) (d T) =
      |discrepancy N A B C H (b T) (d T)| := by
    unfold c
    split
    next h => rw [one_mul,abs_of_nonneg h]
    next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  have ht := weighted_square3 ha hb hc h hz hR hs heff hl H
  simpa only [corr_linear,he] using ht

#print axioms total_square3
end
end Barycenter.Five


namespace Barycenter.Five
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
open Weigh
variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}
variable {P : SetN} {z R k E : ℕ}
lemma short_square3 (h : medium P z R) (hz : 0 < z) (hr : 16 ≤ R)
    (hzr : z ≤ R) (he : z^k*E ≤ R) (hs : z^2*R^2 ≤ N) (heff : Range3 R) (hb : Bound J X Y Z) :
    (∑ U∈trials E P,∑ T∈light z k,delta J U T)^8 ≤
      (N:ℝ)^24*(X*Y*Z)^8*(256*Real.exp 4352)*(log R)^256/z := by
  have ht := total_square3 hb.ha hb.hb hb.hc (h.nice hzr he) hz hr hs heff H
  rw [Weigh.packed,sum_image h.inj] at ht
  have heq : (∑ U∈trials E P,∑ T∈light z k,delta J U T) =
      ∑ x∈tuples P E z k,|Barycenter.Cube.discrepancy N J.A J.B J.C H
        (splitSmall z (join x)) (splitBig z (join x))| := by
    rw [← sum_product']
    apply sum_congr rfl
    intro x hx
    obtain ⟨hu,ht⟩ := mem_product.mp hx
    unfold splitSmall splitBig delta
    rw [(h.recover hx).1,(h.recover hx).2,J.diff (h.info hu).1 (all_pure (mem_filter.mp ht).1)]
  rwa [heq]


#print axioms short_square3
end
end Barycenter.Five
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma tally3 (hw : 1 < w) (hu : Rough (w^7).primesLE u) (ht : u < w^156)
    (few : ∑ p∈marks5 w u,penalty w p < 116) (sqfree : ∀ l∈band5 w,¬l*l ∣ u) :
    u.primeFactorsList.length ≤ 3 := by
  have hu' := hu.1
  let Y := w^68
  let xs := u.primeFactorsList
  let sm := xs.filter (fun v => decide (v ≤ Y))
  let lg := xs.filter (fun v => decide (Y < v))
  have split : sm.length+lg.length = u.primeFactorsList.length := list_partition xs Y

  have hband (l : ℕ) (hl : l∈sm) : l∈band5 w := by
    obtain ⟨hl,hle⟩ := List.mem_filter.mp hl
    have hp := Nat.prime_of_mem_primeFactorsList hl
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨of_decide_eq_true hle,hp⟩,fun h =>
      hu.2 l h (Nat.dvd_of_mem_primeFactorsList hl)⟩
  have nd : sm.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro l
    by_cases h : l ∈ sm
    · have hp := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1
      have hh := List.Sublist.count_le l (show sm.Sublist xs from List.filter_sublist)
      unfold xs at hh
      rw [Nat.primeFactorsList_count_eq] at hh
      by_contra! hbig
      have hdiv := (hp.pow_dvd_iff_le_factorization (by omega : u ≠ 0)).mpr
        (show 2 ≤ u.factorization l by omega)
      rw [sq] at hdiv
      exact sqfree l (hband l h) hdiv
    rw [List.count_eq_zero_of_not_mem h]; decide
  have sub : sm.toFinset ⊆ marks5 w u := by
    intro l h
    have hl := List.mem_toFinset.mp h
    exact mem_filter.mpr ⟨hband l hl,Nat.dvd_of_mem_primeFactorsList (List.mem_filter.mp hl).1⟩
  have hc : (sm.map (penalty w)).sum < 116 := by
    rw [← List.sum_toFinset _ nd]
    exact (sum_le_sum_of_subset sub).trans_lt few
  have bound (p : ℕ) (hp : 1 < p) : w^68 ≤ p*w^(penalty w p) := by
    have hu := Nat.pow_log_le_self w (show p-1 ≠ 0 by omega)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hu.trans (Nat.sub_le p 1)))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by unfold penalty;omega)
  have big (ys : List ℕ) (hy : ∀ l∈ys,1 < l) :
      w^(68*ys.length) ≤ ys.prod*w^((ys.filter (fun v => decide (v ≤ Y))).map (penalty w)).sum := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have hi := ih (fun i h => hy i (by simp [h]))
      have hl := bound l (hy l (by simp))
      rw [List.length_cons,List.prod_cons,mul_add,mul_one,pow_add]
      refine (Nat.mul_le_mul hi hl).trans_eq ?_
      by_cases hh : l ≤ Y
      · simp only [List.filter_cons,decide_eq_true hh,ite_true,List.map_cons,List.sum_cons,pow_add]
        ring
      have hn : penalty w l = 0 := Nat.sub_eq_zero_of_le
        ((Nat.le_log_iff_pow_le hw (by have := hy l (by simp);omega)).mpr (by unfold Y at hh;omega))
      simp only [List.filter_cons,decide_eq_false hh,Bool.false_eq_true,ite_false,hn,pow_zero,mul_one]
      ring
  have hv := big xs (fun _ h => (Nat.prime_of_mem_primeFactorsList h).one_lt)
  change w^(68*u.primeFactorsList.length) ≤ u.primeFactorsList.prod*w^(sm.map (penalty w)).sum at hv
  rw [Nat.prod_primeFactorsList (by omega)] at hv
  by_contra! hn
  have ht' := hv.trans_lt (Nat.mul_lt_mul_of_pos_right ht (by positivity))
  rw [← pow_add] at ht'
  exact ht'.not_ge (Nat.pow_le_pow_right (by omega) (by omega))

end
end Barycenter.Five

namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

def Pass3 (m y w : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧
    Rough (w^7).primesLE (m-r) ∧ (m-r).primeFactorsList.length ≤ 3

lemma defective3 {i : ℕ} (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (hw : 16 ≤ w) (ht : 20*t < w^156) (hn : ¬Pass3 m y w)
    (he : i≠y/2) (hf : trueW z m y i ≠ 0) (hh : validHit y (m+i) (w^7).primesLE ∅) :
    (116:ℝ) ≤ (∑ l∈band5 w,(penalty w l:ℝ)*test (validHit y (m+i) (w^7).primesLE {l})) +
      116*(∑ l∈band5 w,test (validHit y (m+i) ∅ {l*l})) := by
  obtain ⟨_,hm,hy,hc,_,_,hr,hl⟩ := inside h hi
  have hd (p : ℕ) (hp : p ∣ m-(y-i)) : m+i ≡ y [MOD p] := by
    exact ((Nat.modEq_iff_dvd' (by omega : y ≤ m+i)).mpr
      (by rwa [show m+i-y=m-(y-i) by omega])).symm
  by_cases sq : ∃ l∈band5 w, l*l ∣ m-(y-i)
  · obtain ⟨l,h₁,h₂⟩ := sq
    have hs : validHit y (m+i) ∅ {l*l} := by simp [validHit,hd _ h₂]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (test_pos _)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun p => test (validHit y (m+i) ∅ {p*p})) (fun _ _ => test_pos _) h₁) (by norm_num : (0:ℝ)≤116))
    rw [test,ite_eq_left hs,mul_one]
  push Not at sq
  have hfew : 116 ≤ ∑ l∈marks5 w (m-(y-i)),penalty w l := by
    by_contra! hg
    apply hn
    unfold trueW at hf
    obtain ⟨ha,h₃⟩ := mul_ne_zero_iff.mp hf
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    have hrw : Rough (w^7).primesLE (m-(y-i)) := ⟨hl,fun p hp hv => hh.1 p hp (hd p hv)⟩
    exact ⟨i,y-i,⟨hm,prime_of_weight (norm_ne_zero_iff.mp h₁),
      prime_of_weight (norm_ne_zero_iff.mp h₂)⟩,hr,prime_of_weight (norm_ne_zero_iff.mp h₃),
        by omega,hc,by omega,hrw,tally3 (by omega) hrw
          (((Nat.sub_le _ _).trans h.2.2.1).trans_lt ht) (by omega) sq⟩
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => test_pos _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show marks5 w (m-(y-i)) ⊆ band5 w from filter_subset _ _) (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (test_pos _)))
  rw [sum_congr (g:=fun l => (penalty w l:ℝ)) rfl (fun l h₁ => ?_)]
  · exact_mod_cast hfew
  have hs : validHit y (m+i) (w^7).primesLE {l} :=
    ⟨hh.1,by simp [hd _ (mem_filter.mp h₁).2]⟩
  rw [test,ite_eq_left hs,mul_one]


lemma row_cost3 (h : Triple.box t u m y) (hw : 16 ≤ w) (ht : 20*t < w^156)
    (hn : ¬Pass3 m y w) (z : ℕ) :
    116*(trueMass u t m y z).val (w^7).primesLE ∅ ≤
      116*scaleFactor t + (∑ l∈band5 w,(penalty w l:ℝ)*(trueMass u t m y z).val (w^7).primesLE {l}) +
      116*(∑ l∈band5 w,(trueMass u t m y z).val ∅ {l*l}) := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ t by have := h.1;omega) : (1:ℝ) ≤ t)
  have hn' : 0 ≤ scaleFactor t := by unfold scaleFactor;positivity
  have hd : (∑ i∈Triple.segment t u,if i=y/2 then 116*scaleFactor t else 0) ≤ 116*scaleFactor t := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  refine le_trans ?_ (add_le_add_left (add_le_add_left hd _) _)
  simp only [trueMass,measured,empty_union]
  conv_rhs =>
    lhs
    rhs
    simp only [mul_sum]
    rw [sum_comm]
  conv_rhs =>
    rhs
    rhs
    rw [sum_comm]
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have swap (l : ℕ) (x : ℝ) : (penalty w l:ℝ)*(trueW z m y i*x) =
      trueW z m y i*((penalty w l:ℝ)*x) := mul_left_comm _ _ _
  simp only [swap]
  rw [← mul_sum,← mul_sum]
  have hh' : 0 ≤ trueW z m y i := by unfold trueW;positivity
  have ht' (S : SetN) (f : ℕ → ℕ) : 0 ≤ trueW z m y i *
      ∑ l∈band5 w,test (validHit y (m+i) S {f l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => test_pos _)
  have ha : 0 ≤ trueW z m y i * ∑ l∈band5 w,(penalty w l:ℝ)*test (validHit y (m+i) (w^7).primesLE {l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (test_pos _))
  have hb := mul_nonneg (show (0:ℝ) ≤ 116 by norm_num) (ht' ∅ (fun l => l*l))
  by_cases hh : validHit y (m+i) (w^7).primesLE ∅
  · rw [test,ite_eq_left hh,mul_one]
    split
    next =>
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ha) hb
      obtain ⟨h₁,_,_,_,h₂,h₃,_⟩ := inside h hi
      have hs := psmall h.1 z
      unfold trueW scaleFactor
      rw [pow_succ,pow_two]
      exact mul_le_mul (mul_le_mul (hs _ h₁) (hs _ h₂) (norm_nonneg _) (by positivity))
        (hs _ h₃) (norm_nonneg _) (by positivity)
    next he =>
      by_cases hf : trueW z m y i = 0
      · simp [hf]
      rw [zero_add,mul_comm 116,← mul_assoc 116, mul_comm 116 (trueW _ _ _ _),mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left (defective3 h hi hw ht hn he hf hh) hh'
  rw [test,ite_eq_right hh,mul_zero,mul_zero]
  exact add_nonneg (add_nonneg (by split <;> positivity) ha) hb

end
end Barycenter.Five

namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a A : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

structure Stages3 (t z b k R w A : ℕ) : Prop where
  h0 : ready t A z
  h1 : 16 ≤ b
  h2 : b ≤ z
  h3 : b ≤ w
  h4 : w ≤ R
  h5 : b^130*z^89 ≤ t
  h6 : b^k*w^71 ≤ R
  h7 : b^2*R^2 ≤ edgeN t
  h8 : Range3 R

lemma first_stage3 (h : Board t u F) (hw : window t u) (hs : Stages3 t z b k R w A) :
    (F.card:ℝ)*lossMain t z ≤
      ((boardPlane h z).thin b.primesLE).val ∅ ∅ + ((b^130:ℕ):ℝ)^2*unitPrice t A := by
  have hz := hs.h0.2.2.1
  have hd : b^130 ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0 < z^89)).trans hs.h5
  have hh (x : ℕ × ℕ) (hx : x∈F) :=
    true_lower (h x hx).1 (h x hx).2 hz hs.h5 (Nat.primesLE_mono hs.h2)
      (show 2 ≤ b by have := hs.h1;omega) (Subset.refl _) le_rfl
  have he := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at he
  rw [split_identity,union_empty]
  exact he.trans (add_le_add_right (total_budget hs.h0 hw.2.1 hw.2.2 hd F h.in_grid) _)

structure Better3 (t a z b k R w : ℕ) : Prop extends Stages3 t z b k R w (K a) where
  lb : (log t)^(B a) ≤ (b:ℝ)
  ub : ((b^130:ℕ):ℝ) ≤ (log t)^(J a)
  tailb : tail b k ≤ 1/(b:ℝ)
  rt : R ≤ t
  tw : t < (w^7+1)^23

  cap : 20*t < w^156
  frm : From w
  ln : 1000 ≤ log w
  hb : 1000 ≤ b
  fb : From b
  lb' : 1000 ≤ log b

lemma choose3 (W : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ w : ℕ, W ≤ w ∧ 6000 ≤ w ∧ w^154 ≤ t ∧ t < (w+1)^154 := by
  let V := max W 6000
  filter_upwards [eventually_ge_atTop (V^154)] with t ht
  rcases select_level t 154 (by decide) with h|⟨w,_,hw,hw'⟩
  · exact False.elim (h.not_ge ((Nat.pow_le_pow_left
      (by unfold V;omega : 8 ≤ V) 154).trans ht))
  have hv : V ≤ w := by
    by_contra! hh
    exact hw'.not_ge ((Nat.pow_le_pow_left hh 154).trans ht)
  exact ⟨w,(le_max_left _ _).trans hv,(le_max_right _ _).trans hv,hw,hw'⟩


lemma select3 (hI : Input3) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z b k R w : ℕ, Better3 t a z b k R w := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((level_exists (B a)).and ((hg.eventually_ge_atTop 1000).and
    (eventually_from.and (eventually_ge_atTop (2^154)))))
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1000:ℕ)).and
    (eventually_from.and (hg.eventually_ge_atTop 1000)))
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hI
  filter_upwards [first_level a,choose3 (max W R₀),hg.eventually_ge_atTop (B₀:ℝ)] with t h₁ h₂ h₃
  change (B₀:ℝ) ≤ log t at h₃
  obtain ⟨z,k',hz,hr⟩ := h₁
  obtain ⟨w,hw,hw',hs,ht⟩ := h₂
  obtain ⟨⟨b,k,hb⟩,hl,hf,hbig⟩ := hW w ((le_max_left _ _).trans hw)
  have h := hb w le_rfl (by omega)
  change 1000 ≤ log w at hl
  have hl' := hr.2.1
  have hlog : 1 ≤ log t := by linarith only [hl']
  have hp : 1 ≤ log w := by linarith only [hl]
  have hw₁ : w^72 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 72≤154)).trans hs
  have hw₂ : w ≤ w^72 := Nat.le_self_pow (by decide) _
  have hw₃ : log w ≤ log t :=
    Real.log_le_log (by positivity) (by exact_mod_cast hw₂.trans hw₁)
  have hx : log t ≤ (log w)^2 := log_cross hw' ht hr.1 (by norm_num;linarith only [hl])
  have hb₁ := h.1
  have hb₂ : ((b^130:ℕ):ℝ) ≤ (log t)^(J a) := by
    rw [J,pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (h.2.2.2.1.trans (pow_le_pow_left₀ (by linarith only [hp]) hw₃ _)) _
  have hb₃ : b^130 ≤ z := by
    have he : J a ≤ 2*(K a+6) := by unfold K;omega
    exact_mod_cast hb₂.trans ((pow_le_pow_right₀ hlog he).trans hz.2.2.1)
  have hb₄ : b ≤ w := (Nat.le_self_pow (by omega : k+200 ≠ 0) b).trans h.2.2.2.2.2
  have hb₅ : b^k ≤ w := (Nat.pow_le_pow_right (by omega) (by omega : k ≤ k+200)).trans h.2.2.2.2.2
  have hc : 20*t < w^156 := by exact cap_aux8 hw' hbig ht
  have hm : b^k*w^71 ≤ w^72 := by
    exact (Nat.mul_le_mul_right _ hb₅).trans_eq (pow_succ' w 71).symm
  have hz' := hz.1
  have hlow : (log t)^(B a) ≤ (b:ℝ) := (pow_le_pow_left₀ (by linarith only [hlog]) hx (B a)).trans
      (by rw [← pow_mul];exact (pow_le_pow_right₀ hp (by omega : 2*B a ≤ 2*(B a+6))).trans h.2.2.1)
  have he := pow_le_pow_right₀ hlog (by unfold B;omega : 1 ≤ B a)
  rw [pow_one] at he
  obtain ⟨hb',hf',hlb'⟩ := hB₀ b (by exact_mod_cast h₃.trans (he.trans hlow))
  refine ⟨z,b,k,w^72,w,⟨⟨hr,hb₁,(Nat.le_self_pow (by decide : (130:ℕ) ≠ 0) b).trans hb₃,
    hb₄,hw₂,?_,hm,?_,hR₀ _ (((le_max_right _ _).trans hw).trans hw₂)⟩,
    hlow,hb₂,tail_unit h,hw₁,?_,hc,hf,hl,hb',hf',hlb'⟩⟩
  · refine (Nat.mul_le_mul_right _ hb₃).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1≤k'+200)).trans hz.2.2.2.2.2
  · refine (Nat.mul_le_mul_right ((w^72)^2) (Nat.pow_le_pow_left hb₄ 2)).trans ?_
    rw [← pow_mul w 72,← pow_add]
    exact ((Nat.pow_le_pow_right (by omega) (by decide : 2+72*2 ≤ 154)).trans hs).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<100))
  · exact ((Nat.le_mul_of_pos_left _ (by decide : 0<20)).trans_lt hc).trans_le
      ((Nat.pow_le_pow_right (by omega) (by decide : 156 ≤ 7*23)).trans
        (by rw [pow_mul];exact Nat.pow_le_pow_left (Nat.le_succ _) _))

end
end Barycenter.Five

namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def sqMain3 (t w : ℕ) :=
   3*(edgeN t:ℝ)^3*(1*(4*log t)^2*(4*log t))/(w:ℝ)

lemma score_cost3 (h : Board t u F) (hu : window t u) (hs : Better3 t a z b k R w)
    (hf : ∀ x∈F,¬Pass3 x.1 x.2 w) :
    scorer5 ((boardPlane h z).thin b.primesLE) ((w^7).primesLE \ b.primesLE) w ≤
      (F.card:ℝ)*(116*scaleFactor t) + 116*sqMain3 t w := by
  have hw := hs.h1.trans hs.h3
  have hh := sum_le_sum (s:=F) fun x hx => row_cost3 (h x hx).1 hw hs.cap (hf x hx) z
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at hh
  conv_rhs at hh =>
    lhs
    rhs
    rw [sum_comm]
  conv_rhs at hh =>
    rhs
    rhs
    rw [sum_comm]
  have hv := square_cost5 (Combine.bounded h hu.1 hu.2.2 z) hw
  simp_rw [full_any] at hv
  have hbw := hs.h3.trans (Nat.le_self_pow (by decide : (7:ℕ)≠0) w)
  conv_rhs at hh =>
    lhs
    rhs
    simp only [← mul_sum]
  simp_rw [scorer5,split_any,union_sdiff_of_subset (Nat.primesLE_mono hbw)]
  unfold sqMain3
  linarith only [hh,hv]

lemma stage3 (h : Board t u F) (hu : window t u) (hs : Better3 t a z b k R w)
    (hf : ∀ x∈F,¬Pass3 x.1 x.2 w) :
    ∃ L : ℝ, L^8 ≤ loss8 t b R ∧
      ((boardPlane h z).thin b.primesLE).val ∅ ∅/(1080*(log (w^7:ℕ))^4) ≤
        (F.card:ℝ)*(116*scaleFactor t) + 116*sqMain3 t w + 184*(L + priceMain t b k R) := by
  let P := (w^7).primesLE \ b.primesLE
  have hv (i : ℕ) (hi : i∈P) : b < i ∧ i ≤ w^7 := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have hh := Nat.mem_primesLE.mp h₁
    exact ⟨lt_of_not_ge fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,hh.2⟩),hh.1⟩

  have hw := hs.h1.trans hs.h3
  have hr := hw.trans hs.h4
  have hwR : w^7 ≤ R := (Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 71)).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.h1;omega) _)).trans hs.h6)
  have hp : Weigh.medium P b R := ⟨fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2,
    fun i hi => ⟨(hv i hi).1,(hv i hi).2.trans hwR⟩⟩
  have hu' : w^68 ≤ R := (Nat.pow_le_pow_right (by omega) (by decide : 68 ≤ 71)).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.h1;omega) _)).trans hs.h6)
  have hq : Weigh.medium (P∪band5 w) b R := by
    refine ⟨fun l hl => ?_,fun l hl => ?_⟩
    · exact (mem_union.mp hl).elim (hp.1 l) fun h' => (band_info5 h').1
    exact (mem_union.mp hl).elim (hp.2 l) fun h' =>
      ⟨(hs.h3.trans (Nat.le_self_pow (by decide : (7:ℕ)≠0) w)).trans_lt (band_info5 h').2.1,(band_info5 h').2.2.trans hu'⟩
  have hb := Combine.bounded h hu.1 hu.2.2 z
  have he := short_square3 hq (by have := hs.h1;omega) hr (hs.h3.trans hs.h4) hs.h6 hs.h7 hs.h8 hb
  refine ⟨_,he,?_⟩
  have hd := scorer_lower5 ((boardPlane h z).thin b.primesLE)
    (show P ⊆ (w^7).primesLE from sdiff_subset) (fun i hi => (hv i hi).1) ⟨hs.hb,hs.fb,hs.lb'⟩
    ⟨hs.hb.trans hs.h3,hs.frm,hs.ln⟩ (le_refl (w^71))
  exact hd.trans (add_le_add (score_cost3 h hu hs hf)
    (mul_le_mul_of_nonneg_left (total_error hq hs.h1 hr hb _ _) (by norm_num)))

end
end Barycenter.Five

namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma loss_small3 (h : Better3 t a z b k R w) (hl : Large t) {L : ℝ} (he : L^8 ≤ loss8 t b R) :
    L ≤ toler t a := by
  let V := log t
  have hv : 1 ≤ V := by unfold V;linarith [hl.h₁]
  have hp : 0 < V := by linarith
  have hR := h.h1.trans (h.h3.trans h.h4)
  have hr : 0 ≤ log R := log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hrr : log R ≤ V := log_le_log (by positivity) (by exact_mod_cast h.rt)
  have hd := (pow_le_pow_right₀ hv (by unfold B;omega :
    (a+12)*8+1+280 ≤ B a)).trans h.lb
  refine le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) (by unfold toler; have : 0<log t:=hp; positivity)
    (he.trans ?_)
  have hu := squeeze hl.h₂ (by positivity : 0 ≤ (t:ℝ)^24) hv hd
  unfold loss8 edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr 256)
    (by positivity : 0 ≤ (100*(t:ℝ))^24*(1*(4*log t)^2*(4*log t))^8*(256*Real.exp 4352))
      |> fun hv => div_le_div_of_nonneg_right hv (by positivity : 0 ≤ (b:ℝ))) ?_
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · unfold V; ring
  unfold toler
  rw [div_pow,← pow_mul,← pow_mul]

lemma price_small3 (h : Better3 t a z b k R w) (hl : Large t) :
    priceMain t b k R ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hp : 0 < log t := by linarith
  have hR := h.h1.trans (h.h3.trans h.h4)
  have hr : 0 ≤ log R := log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hrr : log R ≤ log t := log_le_log (by positivity) (by exact_mod_cast h.rt)
  have hd := (pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+4 ≤ B a)).trans h.lb
  refine le_trans ?_ (squeeze hl.h₃ (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold priceMain price edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have ht := tail_pos b k
  calc
    _ ≤ 6*(100*(t:ℝ))^3*(1*(4*log t)^2*(4*log t))*(1/(b:ℝ)) * (Real.exp 17 * log t) := by
      have := h.tailb
      gcongr
    _ = _ := by ring

lemma budget_small3 (h : Better3 t a z b k R w) (hl : Large t) :
    ((b^130:ℕ):ℝ)^2*unitPrice t (K a) ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hp : 0 < log t := by linarith
  have hc : 96*1024000*(100:ℝ)^2 ≤ log t := by linarith [hl.h₁]
  have hd := pow_le_pow_right₀ hv (by unfold K;omega : a+12+1+(J a*2+2) ≤ K a)
  refine le_trans ?_ (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.ub 2)
    (by unfold unitPrice scaleD; positivity : 0 ≤ unitPrice t (K a))).trans_eq ?_
  unfold unitPrice scaleD
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_add (log t) (J a*2) 2,pow_mul]
  ring

lemma square_small3 (h : Better3 t a z b k R w) (hl : Large t) :
    sqMain3 t w ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hc : 3*(100:ℝ)^3*64 ≤ log t := by linarith [hl.h₁]
  have hd := ((pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+3 ≤ B a)).trans h.lb).trans
    (Nat.cast_le.mpr h.h3)
  refine le_trans (le_of_eq ?_) (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold sqMain3 edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end Barycenter.Five

namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma economy3 {L T F V : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hf : 0 ≤ F) (hv : 0 ≤ V)
    (he : F*(T/(9600*L^4)) ≤ 1080*L^4*(F*(116*(4*L)^3) + (116*V+184*(V+V)))+V) :
    F*T ≤ L^12*V := by
  have hp : 1 ≤ L := by linarith
  have hp' : 0 < L := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hh : 2*(1080*L^4*(F*(116*(4*L)^3))*(9600*L^4)) ≤ F*T := by
    have h₀ : 2*1080*116*64*9600*L^11 ≤ T := by
      refine le_trans ?_ ht
      rw [show L^12=L^11*L from pow_succ _ 11,mul_comm (L^11)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₀ hf]
  have h₁ : 2*(1080*L^4*(116*V+184*(V+V))+V)*(9600*L^4) ≤ L^12*V := by
    have h₂ := pow_le_pow_right₀ hp (by decide : (4:ℕ) ≤ 8)
    have h₃ := pow_le_pow_right₀ hp (by decide : (9:ℕ) ≤ 12)
    have hu := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^8)
    linarith [mul_le_mul_of_nonneg_right h₂ hv,mul_le_mul_of_nonneg_right h₃ hv,
      mul_le_mul_of_nonneg_right hu hv, show 0 ≤ L^8*V by positivity]
  linarith only [he,hh,h₁]

theorem board3 (h : Board t u F) (hu : window t u) (hs : Better3 t a z b k R w)
    (hl : Large t) (hf : ∀ x∈F,¬Pass3 x.1 x.2 w) :
    (F.card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have ht := hu.1
  have hp : 0 < log t := by linarith [hl.h₁]
  have hz := hs.h0.2.2.1
  have hz' : z ≤ t := (Nat.le_self_pow (by decide : (88:ℕ) ≠ 0) _).trans hs.h0.2.2.2.1
  have hw := hs.h1.trans hs.h3
  have hw' : w^7 ≤ t := ((Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 71)).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.h1;omega) _)).trans hs.h6)).trans hs.rt
  have hz₁ : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hw₁ : 0 < log (w^7:ℕ) := log_pos (by exact_mod_cast (show 1 < w^7 from (by omega : 1 < w).trans_le (Nat.le_self_pow (by decide) _)))
  have hz₂ := log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hz' : (z:ℝ) ≤ t)
  have hw₂ := log_le_log (by positivity : 0 < ((w^7:ℕ):ℝ)) (by exact_mod_cast hw' : ((w^7:ℕ):ℝ) ≤ t)
  have hv : 0 ≤ toler t a := by unfold toler; positivity
  have h₁ := first_stage3 h hu hs.toStages3
  obtain ⟨L,hL,h₂⟩ := stage3 h hu hs hf
  have he := h₂.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left (square_small3 hs hl) (by norm_num : (0:ℝ) ≤ 116)) _)
    (mul_le_mul_of_nonneg_left (add_le_add (loss_small3 hs hl hL)
      (price_small3 hs hl)) (by norm_num : (0:ℝ) ≤ 184)))
  rw [div_le_iff₀ (by positivity),mul_comm _ (1080*(log (w^7:ℕ))^4)] at he
  have hev : ((boardPlane h z).thin b.primesLE).val ∅ ∅ ≤
      1080*(log t)^4*((F.card:ℝ)*(116*(4*log t)^3)+ (116*toler t a + 184*(toler t a+toler t a))) := by
    unfold scaleFactor at he
    rw [add_assoc] at he
    exact he.trans (by gcongr)
  have h₀ : (t:ℝ)/(9600*(log t)^4) ≤ lossMain t z := by unfold lossMain;gcongr
  have hh := (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) F.card)).trans
    (h₁.trans (add_le_add hev (budget_small3 hs hl)))
  have hh' := economy3 hl.h₁ hl.h₄ (Nat.cast_nonneg _) hv hh
  unfold toler at hh'
  rw [pow_add,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh'
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^12 by positivity)
  linarith only [hh']

end
end Barycenter.Five

namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def Strict3 (t u : ℕ) := 1 < u ∧ u.primeFactorsList.length ≤ 3 ∧
  ∀ p : ℕ,p.Prime → p∣u → t < p^23

def Accepted3 (t m y : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ Strict3 t (m-r)

lemma pass3_ok (ht : t < (w^7+1)^23) (h : Pass3 m y w) : Accepted3 t m y := by
  obtain ⟨q,r,hq,hr,hr',hd,hc,he,hp,hs⟩ := h
  have hg (l : ℕ) (hl : Nat.Prime l) (hu : l ∣ m-r) : w^7+1 ≤ l :=
    lt_of_not_ge (fun hlt => hp.2 l (Nat.mem_primesLE.mpr ⟨hlt,hl⟩) hu)
  exact ⟨q,r,hq,hr,hr',hd,hc,he,hp.1,hs,
    fun p h₁ h₂ => ht.trans_le (Nat.pow_le_pow_left (hg p h₁ h₂) _)⟩

def weak3 (t u : ℕ) := (grid t).filter fun x =>
  Triple.box t u x.1 x.2 ∧ Clean x.1 x.2 ∧ ¬Accepted3 t x.1 x.2

lemma weak3_board (t u : ℕ) : Board t u (weak3 t u) := by
  intro x hx
  obtain ⟨_,hh,hg,_⟩ := mem_filter.mp hx
  exact ⟨hh,hg⟩

theorem weak3_bound (hI : Input3) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      ((weak3 t u).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  filter_upwards [select3 hI a,large_eventually] with t hh hl u hu hu'
  obtain ⟨z,b,k,R,w,h⟩ := hh
  refine board3 (weak3_board t u) ⟨h.h0.1,hu,hu'⟩ h hl ?_
  intro x hx he
  obtain ⟨_,hb,_,hn⟩ := mem_filter.mp hx
  exact hn (pass3_ok h.tw he)


def deficient3 (t : ℕ) := weak3 t (6*t) ∪ weak3 t (11*t)

theorem few_deficient3 (hI : Input3) (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((deficient3 t).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weak3_bound hI (a+1),he.eventually_ge_atTop 2] with t h hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hu : ((deficient3 t).card:ℝ) ≤ (weak3 t (6*t)).card + ((weak3 t (11*t)).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  rw [pow_succ] at h₁ h₂
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (show 0≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))]

theorem accepted_grid3 :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      Clean m y → (m,y)∉deficient3 t → Accepted3 t m y := by
  filter_upwards [eventually_ge_atTop 16] with t ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_contra hc
  rcases le_total y m with h|h
  · have hb : Triple.box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : Triple.box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def exceptions3 (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient3 t

lemma exceptions3_count {t : ℕ} (ht : 16 ≤ t) : (exceptions3 t).card ≤ 14*(deficient3 t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient3 t).card ≤ (deficient3 t).card := by
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => offset x.1 x.2 a.1 a.2) (fun _ h => (mem_filter.mp h).2)
    intro x hx y hy he
    obtain ⟨hx,h₁⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hy,h₂⟩ := mem_filter.mp (mem_filter.mp hy).1
    have h₃ := mem_Ico.mp (mem_product.mp hx).1
    have h₄ := mem_Ico.mp (mem_product.mp hy).1
    unfold Mid at h₁ h₂
    simp only [offset,Prod.mk.injEq] at he
    apply Prod.ext <;> omega
  have hh := (card_biUnion_le (s:=cases14) (t:=fun a =>
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient3 t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_exceptions3 (hI : Input3) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions3 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_deficient3 hI (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((exceptions3 t).card:ℝ) ≤ 14*(deficient3 t).card := by exact_mod_cast exceptions3_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((deficient3 t).card:ℝ)*(log t)^A by positivity)])


theorem every_shift3 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions3 t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) → Accepted3 t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [accepted_grid3,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem within_two3 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions3 t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Accepted3 t (2*n+2*e) y := by
  filter_upwards [every_shift3,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr hg)⟩


theorem relative3 (hI : Input3) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions3 t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_exceptions3 hI (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((exceptions3 t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]


end
end Barycenter.Five
#print axioms Barycenter.Five.tally3
#print axioms Barycenter.Five.row_cost3
#print axioms Barycenter.Five.select3
#print axioms Barycenter.Five.stage3
#print axioms Barycenter.Five.board3
#print axioms Barycenter.Five.weak3_bound
#print axioms Barycenter.Five.few_exceptions3
#print axioms Barycenter.Five.every_shift3
#print axioms Barycenter.Five.within_two3
#print axioms Barycenter.Five.relative3
