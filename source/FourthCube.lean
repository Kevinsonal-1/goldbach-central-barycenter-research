-- Centered sieve estimate for the fourth barycenter form.
-- Partial result. Build ThreePrimes first.
import ThreePrimes

-- CubePeriod
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

def test (P : Prop) : ℝ := if P then 1 else 0
def hit (d H n : ℕ) := test (n ≡ H [MOD d])
def residual (d H n : ℕ) := hit d H n - 1/(d:ℝ)
def classAt (P : ℕ → Prop) (L : ℕ) :=
  ∀ u : ℕ, P u → ∀ v : ℕ, P v ↔ v ≡ u [MOD L]

lemma total_class {P : ℕ → Prop} {L M : ℕ} (h : classAt P L) (hl : 0<L)
    (hm : L ∣ M) {u : ℕ} (hu : P u) :
    ∑ a∈range M, test (P a) = (M:ℝ)/L := by
  simp_rw [h u hu]
  have hx (a : ℕ) : test (a ≡ u [MOD L]) = if a ≡ u [MOD L] then 1 else 0 := by
    by_cases h : a ≡ u [MOD L] <;> simp [test,h]
  simp_rw [hx]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card M hl u,Nat.mod_eq_zero_of_dvd hm]
  rw [ite_eq_right (by omega),add_zero]
  exact Nat.cast_div hm (by positivity)

lemma class_upper {P : ℕ → Prop} {L M : ℕ} (h : classAt P L) (hl : 0<L)
    (hm : L ∣ M) : ∑ a∈range M, test (P a) ≤ (M:ℝ)/L := by
  by_cases he : ∃ u, P u
  · obtain ⟨u,hu⟩ := he
    exact (total_class h hl hm hu).le
  push Not at he
  simp only [test,he,ite_false,sum_const_zero]
  positivity

lemma joint {P : ℕ → Prop} {L : ℕ} (h : classAt P L) (d n H : ℕ) :
    classAt (fun a => P a ∧ n+a ≡ H [MOD d]) (Nat.lcm L d) := by
  rintro u ⟨hu,he⟩ v
  dsimp only
  rw [h u hu,← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact and_congr_right fun _ =>
    ⟨fun hv => Nat.ModEq.add_left_cancel' n (hv.trans he.symm),
      fun hv => (hv.add_left n).trans he⟩

lemma hit_residue (H n d : ℕ) :
    ∃ r : ℕ, n+r ≡ H [MOD d] ∨ d=0 := by
  by_cases hd : d=0
  · exact ⟨0,Or.inr hd⟩
  have hh : n ≤ d*n + H := by nlinarith [show 1≤d by omega]
  refine ⟨d*n+H-n,Or.inl ?_⟩
  rw [Nat.add_sub_of_le hh]
  exact Nat.ModEq.modulus_mul_add

lemma test_mul (P Q : Prop) : test P*test Q = test (P∧Q) := by
  by_cases h : P <;> simp [test,h]

lemma cancel_period {P : ℕ → Prop} {L d : ℕ} (hl : 0 < L) (hd : 0 < d)
    (hc : L.Coprime d) (h : classAt P L) (H n : ℕ) :
    ∑ a∈range (Nat.lcm L d), test (P a) * residual d H (n+a) = 0 := by
  by_cases he : ∃ u, P u
  · obtain ⟨u,hu⟩ := he
    obtain ⟨r,hr⟩ := hit_residue H n d
    have hf := (Nat.chineseRemainder hc u r).property
    have hj : P (Nat.chineseRemainder hc u r) ∧
        n+(Nat.chineseRemainder hc u r).val ≡ H [MOD d] :=
      ⟨(h u hu _).mpr hf.1,(hf.2.add_left n).trans (hr.resolve_right hd.ne')⟩
    simp only [residual,hit,mul_sub,test_mul,sum_sub_distrib,← sum_mul]
    rw [total_class (joint h d n H) (Nat.lcm_pos hl hd) (dvd_refl _) hj,
      total_class h hl (Nat.dvd_lcm_left L d) hu,hc.lcm_eq_mul,Nat.cast_mul]
    field_simp
    ring
  push Not at he
  simp [test,he]

end
end Barycenter.Cube

-- CubeShared
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

lemma class_unique {L p d H n r : ℕ} {P : ℕ → ℕ → Prop}
    (hdp : p ∣ d) (h : ∀ b, classAt (P b) L)
    (hr : ∀ b a, P b a → r+a+b ≡ H [MOD p]) :
    ∑ b∈range p, ∑ a∈range (Nat.lcm L d),test (P b a ∧ n+a ≡ H [MOD d]) ≤ 1 := by
  let F := fun x : ℕ × ℕ => P x.1 x.2 ∧ n+x.2 ≡ H [MOD d]
  let S := range p ×ˢ range (Nat.lcm L d)
  have hu : (S.filter F).card ≤ 1 := by
    rw [card_le_one]
    rintro ⟨b,a⟩ hx ⟨b',a'⟩ hy
    obtain ⟨hs,hx⟩ := mem_filter.mp hx
    obtain ⟨hs',hy⟩ := mem_filter.mp hy
    change P b a ∧ n+a ≡ H [MOD d] at hx
    change P b' a' ∧ n+a' ≡ H [MOD d] at hy
    obtain ⟨hb,ha⟩ := mem_product.mp hs
    obtain ⟨hb',ha'⟩ := mem_product.mp hs'
    have he := Nat.ModEq.add_left_cancel' n (hx.2.trans hy.2.symm)
    have he' := (hr b a hx.1).trans (hr b' a' hy.1).symm
    have hv := ((he.of_dvd hdp).add_left r).add_left_cancel he'
    have hb₁ : b=b' := (Nat.mod_eq_of_lt (mem_range.mp hb)).symm.trans
      (Eq.trans hv (Nat.mod_eq_of_lt (mem_range.mp hb')))
    subst b'
    have hu := Nat.mod_lcm ((h b a' hy.1 a).mp hx.1) he
    have ha₁ : a=a' := (Nat.mod_eq_of_lt (mem_range.mp ha)).symm.trans
      (Eq.trans hu (Nat.mod_eq_of_lt (mem_range.mp ha')))
    rw [ha₁]
  have ht : (∑ x∈S, test (F x)) ≤ 1 := by
    rw [show (∑ x∈S, test (F x)) = ∑ _∈S.filter F, (1:ℝ) from by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hq : P x.1 x.2 ∧ n+x.2 ≡ H [MOD d] <;> simp [F,test,hq],sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hu
  unfold S at ht
  rw [sum_product] at ht
  exact ht

lemma class_main {L p d : ℕ} {P : ℕ → ℕ → Prop}
    (hl : 0 < L) (hd : 0 < d) (hp : p ∣ L) (hdp : p ∣ d) (h : ∀ b, classAt (P b) L) :
    ∑ b∈range p, ∑ a∈range (Nat.lcm L d),test (P b a)*(1/(d:ℝ)) ≤ 1 := by
  simp_rw [← sum_mul]
  have he := sum_le_sum (s:=range p) (fun b _ => class_upper (h b) hl (Nat.dvd_lcm_left L d))
  rw [sum_const,card_range,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/(d:ℝ))).trans ?_
  have hp' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d hl) (Nat.dvd_gcd hp hdp)
  have he' := (Nat.mul_le_mul_right (Nat.lcm L d) hp').trans_eq (Nat.gcd_mul_lcm L d)
  field_simp
  exact_mod_cast he'

lemma shared_period {L p d H n r : ℕ} {P : ℕ → ℕ → Prop}
    (hl : 0 < L) (hd : 0 < d) (hp : p ∣ L) (hdp : p ∣ d) (h : ∀ b, classAt (P b) L)
    (hr : ∀ b a, P b a → r+a+b ≡ H [MOD p]) :
    |∑ b∈range p, ∑ a∈range (Nat.lcm L d),test (P b a) * residual d H (n+a)| ≤ 1 := by
  simp only [residual,hit,mul_sub,test_mul,sum_sub_distrib]
  have hp₁ (Q : Prop) : 0 ≤ test Q := by unfold test; split <;> simp
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (sum_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_nonneg (hp₁ _) (by positivity))).trans
      (class_unique (n:=n) hdp h hr),
    (sub_le_self _ (sum_nonneg fun i _ => sum_nonneg fun j _ => hp₁ _)).trans
      (class_main hl hd hp hdp h)⟩

end
end Barycenter.Cube

-- CubeAxis
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
abbrev Axis := Fin 3
abbrev Vertex := Axis → Bool
abbrev Coord := Axis × Bool
abbrev Point := Coord → ℕ
def base : Vertex := fun _ => false
def atV (x : Point) (v : Vertex) := ∑ i : Axis, x (i,v i)
def slide (i : Axis) (a b : ℕ) (x : Point) : Point :=
  fun j => x j + if j.1=i then (a+if j.2 then b else 0) else 0

lemma atV_slide (i : Axis) (a b : ℕ) (x : Point) (v : Vertex) :
    atV (slide i a b x) v = atV x v + a + if v i then b else 0 := by
  simp [atV,slide,sum_add_distrib,add_assoc]

def allHit (D : Vertex → ℕ) (H : ℕ) (x : Point) :=
  ∀ v, atV x v ≡ H [MOD D v]

def period (D : Vertex → ℕ) := univ.lcm D
def mixed (D : Vertex → ℕ) (d H : ℕ) (x : Point) : ℝ :=
  test (allHit D H x) * residual d H (atV x base)

lemma period_dvd (D : Vertex → ℕ) : period D ∣ ∏ v,D v :=
  Finset.lcm_dvd fun _ hv => dvd_prod_of_mem _ hv

lemma period_pos {D : Vertex → ℕ} (h : ∀ v, 0 < D v) : 0 < period D :=
  Nat.pos_of_dvd_of_pos (period_dvd D) (prod_pos fun v _ => h v)

lemma period_iff (D : Vertex → ℕ) (a b : ℕ) :
    a ≡ b [MOD period D] ↔ ∀ v, a ≡ b [MOD D v] := by
  rcases le_total a b with h|h
  · simp only [Nat.modEq_iff_dvd' h,period,Finset.lcm_dvd_iff,mem_univ,forall_const]
  rw [Nat.ModEq.comm]
  simp_rw [Nat.modEq_iff_dvd' h]
  simp only [period,Finset.lcm_dvd_iff,mem_univ,forall_const]
  exact forall_congr' fun v => (Nat.modEq_iff_dvd' (n:=D v) h).symm.trans Nat.ModEq.comm

lemma class_slide (D : Vertex → ℕ) (H : ℕ) (x : Point) (i : Axis) (b : ℕ) :
    classAt (fun a => allHit D H (slide i a b x)) (period D) := by
  intro a ha c
  dsimp only [allHit] at ha ⊢
  simp_rw [atV_slide] at ha ⊢
  rw [period_iff]
  refine forall_congr' fun v => ?_
  constructor
  · intro h
    exact Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ (h.trans (ha v).symm))
  · intro h
    exact ((h.add_left _).add_right _).trans (ha v)

lemma period_prime {D : Vertex → ℕ} {p : ℕ} (hp : p.Prime) (h : p ∣ period D) :
    ∃ v, p ∣ D v := by
  obtain ⟨v,_,hv⟩ := (hp.prime.dvd_finsetProd_iff D).mp (h.trans (period_dvd D))
  exact ⟨v,hv⟩

lemma shared_axis {D : Vertex → ℕ} {d p : ℕ} (hp : p.Prime)
    (h₀ : (D base).Coprime d) (hpL : p ∣ period D) (hpd : p ∣ d) :
    ∃ i : Axis, ∃ v, v i = true ∧ p ∣ D v := by
  obtain ⟨v,hv⟩ := period_prime hp hpL
  have hh : v ≠ base := by
    intro h
    rw [h] at hv
    exact hp.not_dvd_one (h₀.gcd_eq_one ▸ Nat.dvd_gcd hv hpd)
  have he : ∃ i, v i = true := by
    by_contra! h
    exact hh (funext fun i => by specialize h i; simp_all [base])
  obtain ⟨i,hi⟩ := he
  exact ⟨i,v,hi,hv⟩

end
end Barycenter.Cube

-- CubeCycle
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

def rough (d z : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → z ≤ p

lemma coprime_sum {D : Vertex → ℕ} {d : ℕ} (hd : 0 < d) (h : ∀ v, 0 < D v)
    (hc : (period D).Coprime d) (H : ℕ) (x : Point) (i : Axis) (b : ℕ) :
    ∑ a∈range (Nat.lcm (period D) d), mixed D d H (slide i a b x) = 0 := by
  have he := cancel_period (period_pos h) hd hc (class_slide D H x i b) H (atV x base)
  simpa only [mixed,atV_slide,show base i=false from rfl,Bool.false_eq_true,ite_false,add_zero]
    using he

lemma shared_sum {D : Vertex → ℕ} {d p : ℕ} (hd : 0 < d) (h : ∀ v, 0 < D v)
    (hpL : p ∣ period D) (hpd : p ∣ d)
    {i : Axis} {v : Vertex} (hi : v i = true) (hv : p ∣ D v) (H : ℕ) (x : Point) :
    |∑ b∈range p, ∑ a∈range (Nat.lcm (period D) d), mixed D d H (slide i a b x)| ≤ 1 := by
  have hr (b a : ℕ) (ha : allHit D H (slide i a b x)) :
      atV x v + a + b ≡ H [MOD p] := by
    have he := (ha v).of_dvd hv
    rwa [atV_slide,hi,ite_eq_left rfl] at he
  have he := shared_period (n:=atV x base) (period_pos h) hd hpL hpd
    (class_slide D H x i) hr
  simpa only [mixed,atV_slide,show base i=false from rfl,Bool.false_eq_true,ite_false,add_zero]
    using he

theorem cycle_saving {D : Vertex → ℕ} {d z : ℕ}
    (hd : 0 < d) (h : ∀ v, 0 < D v)
    (h₀ : (D base).Coprime d) (hz₀ : 0 < z) (hz : rough d z) (H : ℕ) :
    ∃ (i : Axis) (p : ℕ), 0 < p ∧ p ≤ d ∧ ∀ x : Point,
      |∑ b∈range p, ∑ a∈range (Nat.lcm (period D) d), mixed D d H (slide i a b x)| ≤ (p:ℝ)/z := by
  by_cases hc : (period D).Coprime d
  · refine ⟨0,1,by decide,hd,?_⟩
    intro x
    simp_rw [coprime_sum hd h hc]
    simp only [sum_const_zero,abs_zero]
    positivity
  have hn : Nat.gcd (period D) d ≠ 1 := hc
  obtain ⟨p,hp,hh⟩ := Nat.exists_prime_and_dvd hn
  have hpL := hh.trans (Nat.gcd_dvd_left _ _)
  have hpd := hh.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨i,v,hi,hv⟩ := shared_axis hp h₀ hpL hpd
  refine ⟨i,p,hp.pos,Nat.le_of_dvd hd hpd,?_⟩
  intro x
  refine (shared_sum hd h hpL hpd hi hv H x).trans ?_
  rw [one_le_div (by positivity)]
  exact_mod_cast hz p hp hpd

end
end Barycenter.Cube

-- CubeBlock
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

def block (N : ℕ) : Finset Point := Fintype.piFinset fun _ => range N

lemma block_mem {N : ℕ} {x : Point} : x∈block N ↔ ∀ c, x c < N := by
  simp [block,Fintype.mem_piFinset]

lemma block_count (N : ℕ) : (block N).card = N^6 := by
  simp [block,Coord,Axis,Fintype.card_prod]

lemma slide_inj (i : Axis) (a b : ℕ) : Function.Injective (slide i a b) := by
  intro x y h
  funext j
  exact Nat.add_right_cancel (congrFun h j)

lemma shell {N R : ℕ} (h : R ≤ N) :
    ((N:ℝ)+2*R)^6-(N:ℝ)^6 ≤ 3000*R*(N:ℝ)^5 := by
  have hh : (R:ℝ) ≤ N := by exact_mod_cast h
  have he := abs_pow_sub_pow_le ((N:ℝ)+2*R) (N:ℝ) 6
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*R),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ N+2*R),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
      max_eq_left (by linarith)] at he
  refine ((le_abs_self _).trans he).trans ?_
  calc
    _ ≤ 2*(R:ℝ)*6*(3*(N:ℝ))^5 := by norm_num;gcongr;linarith
    _ ≤ _ := by linarith [show 0 ≤ (R:ℝ)*N^5 by positivity]

lemma omission {N R : ℕ} (h : R ≤ N) (f : Point → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {S : Finset Point} (hs : S ⊆ block (N+2*R)) (hc : S.card=N^6) :
    |∑ x∈block (N+2*R),f x - ∑ x∈S,f x| ≤ 3000*R*(N:ℝ)^5 := by
  rw [← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hf x).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs),block_count,hc]
  push_cast
  exact shell h

lemma shifted_block {N R : ℕ} (h : R ≤ N) (f : Point → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (i : Axis) {a b : ℕ} (ha : a ≤ R) (hb : b ≤ R) :
    |∑ x∈block N,f x - ∑ x∈block N,f (slide i a b x)| ≤ 6000*R*(N:ℝ)^5 := by
  have hs : (block N).image (slide i a b) ⊆ block (N+2*R) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply block_mem.mpr
    intro c
    have := block_mem.mp hy c
    unfold slide
    split_ifs <;> omega
  have hc : ((block N).image (slide i a b)).card=N^6 :=
    (card_image_of_injective _ (slide_inj i a b)).trans (block_count N)
  have he := omission h f hf hs hc
  rw [sum_image (slide_inj i a b).injOn] at he
  have h₁ := omission h f hf (show block N ⊆ block (N+2*R) from
    fun _ hx => block_mem.mpr fun _ => lt_of_lt_of_le (block_mem.mp hx _) (by omega)) (block_count N)
  exact (abs_sub_le _ (∑ x∈block (N+2*R), f x) _).trans (by
    rw [abs_sub_comm _ (∑ x∈block (N+2*R), f x)]
    linarith)

end
end Barycenter.Cube

-- CubeMixed
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

lemma mixed_bound {D : Vertex → ℕ} {d H : ℕ} (hd : 0 < d) (x : Point) :
    |mixed D d H x| ≤ 1 := by
  have hh : 1/(d:ℝ) ≤ 1 := (div_le_self (by norm_num) (by exact_mod_cast hd))
  have hp : 0 ≤ 1/(d:ℝ) := by positivity
  unfold mixed residual hit test
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma total_block {R N p z : ℕ} (hr : 0 < R) (hp : 0 < p) (hz : 0 < z)
    (hpr : p ≤ R) (hrn : R ≤ N)
    (f : Point → ℝ) (hf : ∀ x, |f x| ≤ 1) (i : Axis)
    (hh : ∀ x, |∑ b∈range p, ∑ a∈range R, f (slide i a b x)| ≤ (p:ℝ)/z) :
    |∑ x∈block N,f x| ≤ (N:ℝ)^6/(z*R:ℝ)+6000*R*(N:ℝ)^5 := by
  let S := ∑ x∈block N,f x
  let T := ∑ b∈range p, ∑ a∈range R, ∑ x∈block N,f (slide i a b x)
  have h₁ : |(p:ℝ)*(R*S)-T| ≤ (p:ℝ)*(R*(6000*R*(N:ℝ)^5)) := by
    have hg := sum_le_sum (s:=range p) (fun b hb => sum_le_sum (s:=range R)
      (fun a ha => shifted_block hrn f hf i (mem_range.mp ha).le ((mem_range.mp hb).le.trans hpr)))
    have hu := (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=range p)
      fun b _ => abs_sum_le_sum_abs (fun a => S-∑ x∈block N,f (slide i a b x)) (range R)).trans hg)
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hu
    exact hu
  have h₂ : |T| ≤ (N:ℝ)^6*(p/z:ℝ) := by
    unfold T
    simp_rw [sum_comm (s:=range R) (t:=block N)]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hh x).trans ?_)
    rw [sum_const,block_count,nsmul_eq_mul,Nat.cast_pow]
  have he := (abs_sub_abs_le_abs_sub ((p:ℝ)*(R*S)) T).trans h₁
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R)] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p*R by positivity)
  change (p:ℝ)*R*|S| ≤ _
  rw [mul_add,show (p:ℝ)*R*((N:ℝ)^6/(z*R:ℝ))=(N:ℝ)^6*(p/z:ℝ) by field_simp]
  linarith

theorem mixed_saving {N d z : ℕ} {D : Vertex → ℕ}
    (hd : 0 < d) (h : ∀ v, 0 < D v)
    (h₀ : (D base).Coprime d) (hz₀ : 0 < z) (hz : rough d z) (H : ℕ)
    (hs : 6000*z*(Nat.lcm (period D) d)^2 ≤ N) :
    |∑ x∈block N, mixed D d H x| ≤ 2*(N:ℝ)^6/(z*(Nat.lcm (period D) d):ℝ) := by
  let R := Nat.lcm (period D) d
  obtain ⟨i,p,hp,hp',he⟩ := cycle_saving hd h h₀ hz₀ hz H
  have hr : 0 < R := Nat.lcm_pos (period_pos h) hd
  have hpr : p ≤ R := hp'.trans (Nat.le_of_dvd hr (Nat.dvd_lcm_right _ _))
  have hrn : R ≤ N := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) R).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 6000*z)).trans hs)
  have hx : 6000*(z:ℝ)*(R:ℝ)^2 ≤ N := by exact_mod_cast hs
  have hb : 6000*(R:ℝ)*(N:ℝ)^5 ≤ (N:ℝ)^6/(z*R:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (N:ℝ)^5)]
  refine (total_block hr hp hz₀ hpr hrn _ (mixed_bound hd) i he).trans ?_
  change _ ≤ 2*(N:ℝ)^6/(z*R:ℝ)
  rw [mul_div_assoc]
  linarith

end
end Barycenter.Cube

-- CubeSplit
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

def combined (B D : Vertex → ℕ) := period fun v => B v * D v
def drop (D : Vertex → ℕ) (v : Vertex) := Function.update D v 1
def prodWeight (B D : Vertex → ℕ) (H : ℕ) (A : Finset Vertex) (x : Point) :=
  ∏ v : Vertex, hit (B v) H (atV x v) *
    if v=base ∨ v∈A then residual (D v) H (atV x v) else hit (D v) H (atV x v)

lemma positive_drop {D : Vertex → ℕ} (hd : ∀ v, 0 < D v) (v w : Vertex) :
    0 < drop D v w := by unfold drop; rw [Function.update_apply]; split <;> simp [hd]

lemma combined_pos {B D : Vertex → ℕ} (hb : ∀ v, 0 < B v) (hd : ∀ v, 0 < D v) :
    0 < combined B D := period_pos fun v => Nat.mul_pos (hb v) (hd v)

lemma inside_combined (B D : Vertex → ℕ) (v : Vertex) :
    B v * D v ∣ combined B D := Finset.dvd_lcm (f:=fun v => B v * D v) (mem_univ v)

lemma drop_lower (B D : Vertex → ℕ) (v : Vertex) :
    combined B (drop D v) ∣ combined B D := by
  conv_lhs => unfold combined period
  apply Finset.lcm_dvd
  intro w _
  refine dvd_trans ?_ (inside_combined B D w)
  by_cases h : w=v
  · subst w
    simp [drop]
  simp [drop,h]

lemma drop_upper (B D : Vertex → ℕ) (v : Vertex) :
    combined B D ∣ combined B (drop D v) * D v := by
  conv_lhs => unfold combined period
  apply Finset.lcm_dvd
  intro w _
  have hh := inside_combined B (drop D v) w
  by_cases h : w=v
  · subst w
    simp [drop] at hh
    exact Nat.mul_dvd_mul hh (dvd_refl _)
  simp [drop,h] at hh
  exact hh.trans (dvd_mul_right _ _)

lemma drop_period {B D : Vertex → ℕ} (h : (B base).Coprime (D base)) :
    Nat.lcm (combined B (drop D base)) (D base) = combined B D := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (drop_lower _ _ _) ((dvd_mul_left _ _).trans (inside_combined B D base))
  conv_lhs => unfold combined period
  apply Finset.lcm_dvd
  intro w _
  have hh := inside_combined B (drop D base) w
  by_cases h' : w=base
  · subst w
    simp [drop] at hh
    exact h.mul_dvd_of_dvd_of_dvd (hh.trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)
  simp [drop,h'] at hh
  exact hh.trans (Nat.dvd_lcm_left _ _)

lemma product_test {ι : Type} (S : Finset ι) (P : ι → Prop) :
    ∏ v∈S,test (P v) = test (∀ v∈S,P v) := by
  induction S using Finset.induction_on with
  | empty => simp [test]
  | @insert v S hv ih =>
    rw [prod_insert hv,ih,test_mul]
    simp only [forall_mem_insert]

lemma hit_joint {b d : ℕ} (h : b.Coprime d) (H n : ℕ) :
    hit b H n * hit d H n = hit (b*d) H n := by
  unfold hit
  rw [test_mul,Nat.modEq_and_modEq_iff_modEq_lcm,h.lcm_eq_mul]

lemma split_base {B D : Vertex → ℕ} (hc : ∀ v, (B v).Coprime (D v)) (H : ℕ) (x : Point) :
    prodWeight B D H ∅ x =
      mixed (fun v => B v*drop D base v) (D base) H x := by
  unfold mixed allHit
  rw [show test (∀ v, atV x v ≡ H [MOD B v*drop D base v]) =
      ∏ v : Vertex,hit (B v*drop D base v) H (atV x v) by
        unfold hit; rw [product_test];simp]
  unfold prodWeight
  rw [← prod_erase_mul _ _ (mem_univ base),← prod_erase_mul univ
    (fun v => hit (B v*drop D base v) H (atV x v)) (mem_univ base),mul_assoc]
  congr 1
  · apply prod_congr rfl
    intro v hv
    have h := (mem_erase.mp hv).1
    simp [drop,h,hit_joint (hc v)]
  simp [drop]

end
end Barycenter.Cube

-- CubeInsert
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

lemma insert_split (B D : Vertex → ℕ) (H : ℕ) {A : Finset Vertex} {v : Vertex}
    (hv : v∉A) (hvb : v≠base) (x : Point) :
    prodWeight B D H (insert v A) x =
      prodWeight B D H A x - prodWeight B (drop D v) H A x / D v := by
  let f := fun (d : Vertex → ℕ) (S : Finset Vertex) (w : Vertex) =>
    hit (B w) H (atV x w) *
      if w=base ∨ w∈S then residual (d w) H (atV x w) else hit (d w) H (atV x w)
  let T := univ.erase v
  have he : ∏ w∈T, f D (insert v A) w = ∏ w∈T, f D A w := by
    apply prod_congr rfl
    intro w hw
    simp [f,(mem_erase.mp hw).1]
  have hf : ∏ w∈T, f (drop D v) A w = ∏ w∈T, f D A w := by
    apply prod_congr rfl
    intro w hw
    simp [f,drop,(mem_erase.mp hw).1]
  change (∏ w,f D (insert v A) w) = (∏ w,f D A w) - (∏ w,f (drop D v) A w) / D v
  rw [← prod_erase_mul _ (f D (insert v A)) (mem_univ v),
      ← prod_erase_mul _ (f D A) (mem_univ v),
      ← prod_erase_mul _ (f (drop D v) A) (mem_univ v)]
  unfold T at he hf
  rw [he,hf]
  have hh (n : ℕ) : hit 1 H n=1 := by simp [hit,test,Nat.ModEq,Nat.mod_one]
  have hu : f (drop D v) A v = hit (B v) H (atV x v) := by simp [f,drop,hvb,hv,hh]
  have ha : f D A v = hit (B v) H (atV x v)*hit (D v) H (atV x v) := by simp [f,hvb,hv]
  have hb : f D (insert v A) v = hit (B v) H (atV x v)*residual (D v) H (atV x v) := by simp [f]
  rw [hu,ha,hb,residual]
  ring

lemma combine_est {S T X U V d z : ℝ} (hd : 0<d) (hz : 0<z)
    (hu : 0<U) (hv : 0<V) (hx : 0≤X) (h : U ≤ V*d)
    (hs : |S| ≤ X/(z*U)) (ht : |T| ≤ X/(z*V)) :
    |S-T/d| ≤ 2*X/(z*U) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hd]
  have he : |T|/d ≤ X/(z*U) := by
    refine (div_le_div_of_nonneg_right ht hd.le).trans ?_
    rw [div_le_iff₀ hd,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ X*z by positivity)]
  rw [mul_div_assoc]
  linarith

end
end Barycenter.Cube

-- CubeProd
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

lemma prod_saving {N z : ℕ} {B : Vertex → ℕ}
    (hb : ∀ v, 0 < B v) (hz₀ : 0 < z) (H : ℕ)
    (A : Finset Vertex) (ha : base∉A) {D : Vertex → ℕ} (hd : ∀ v, 0 < D v)
    (hc : ∀ v, (B v).Coprime (D v)) (hz : rough (D base) z)
    (hs : 6000*z*(combined B D)^2 ≤ N) :
    |∑ x∈block N, prodWeight B D H A x| ≤
      2^(A.card+1)*(N:ℝ)^6/(z*(combined B D):ℝ) := by
  induction A using Finset.induction_on generalizing D with
  | empty =>
    simp_rw [split_base hc]
    have hl : Nat.lcm (period fun v => B v * drop D base v) (D base) = combined B D :=
      drop_period (hc base)
    have hh : (B base * drop D base base).Coprime (D base) := by simpa [drop] using hc base
    have he := mixed_saving (N:=N) (D:=fun v => B v * drop D base v) (hd base)
      (fun v => Nat.mul_pos (hb v) (positive_drop hd base v)) hh hz₀ hz H (by rw [hl]; exact hs)
    rw [hl] at he
    simpa using he
  | @insert v A hv ih =>
    have hvb : v ≠ base := fun h => ha (by rw [h]; simp)
    have ha' : base∉A := fun h => ha (mem_insert_of_mem h)
    have hp := positive_drop hd v
    have hc' (w : Vertex) : (B w).Coprime (drop D v w) := by
      by_cases hh : w=v
      · simp [drop,hh]
      simpa [drop,hh] using hc w
    have h₁ := combined_pos hb hd
    have h₂ := combined_pos hb hp
    have hm := Nat.le_of_dvd h₁ (drop_lower B D v)
    have h₃ : 6000*z*(combined B (drop D v))^2 ≤ N :=
      le_trans (by gcongr : 6000*z*(combined B (drop D v))^2 ≤ 6000*z*(combined B D)^2) hs
    have hh := Nat.le_of_dvd (Nat.mul_pos h₂ (hd v)) (drop_upper B D v)
    have hu := ih ha' hd hc hz hs
    have hw := ih ha' hp hc' (by simpa [drop,hvb.symm] using hz) h₃
    simp_rw [insert_split B D H hv hvb,sum_sub_distrib,← sum_div]
    rw [card_insert_of_notMem hv,pow_succ' _ (A.card+1),mul_assoc 2]
    exact combine_est (by exact_mod_cast hd v) (by exact_mod_cast hz₀) (by exact_mod_cast h₁)
      (by exact_mod_cast h₂) (by positivity) (by exact_mod_cast hh) hu hw

end
end Barycenter.Cube

-- CubeGroup
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
open Triple

abbrev Assignment := Vertex → Finset ℕ
def domain (S : Finset (Finset ℕ)) : Finset Assignment := Fintype.piFinset fun _ => S
def support (A : Assignment) := univ.biUnion A

lemma dom_iff {S : Finset (Finset ℕ)} {A : Assignment} :
    A∈domain S ↔ ∀ v, A v ∈ S := Fintype.mem_piFinset

lemma v_card : Fintype.card Vertex = 8 := by simp [Vertex,Axis]

lemma dom_card (S : Finset (Finset ℕ)) : (domain S).card = S.card^8 := by
  rw [domain,Fintype.card_piFinset,prod_const,card_univ,v_card]

lemma sub_support (A : Assignment) (v : Vertex) : A v ⊆ support A :=
  fun _ h => mem_biUnion.mpr ⟨v,mem_univ v,h⟩

lemma support_sub {A : Assignment} {P : Finset ℕ} (ha : A∈domain P.powerset) :
    support A ⊆ P := by
  intro i hi
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
  exact mem_powerset.mp (dom_iff.mp ha v) hv

lemma support_count (S : Finset (Finset ℕ)) (T : Finset ℕ) :
    ((domain S).filter fun A => support A=T).card ≤ 256^T.card := by
  have hs : ((domain S).filter fun A => support A=T) ⊆ domain T.powerset := by
    intro A ha
    apply dom_iff.mpr
    intro v
    rw [← (mem_filter.mp ha).2]
    exact mem_powerset.mpr (sub_support A v)
  refine (card_le_card hs).trans_eq ?_
  rw [dom_card,card_powerset,← pow_mul,mul_comm T.card,pow_mul]
  rfl

lemma lcm_support (A : Assignment) (ha : ∀ v, pure (A v)) :
    period (fun v => modP (A v)) = modP (support A) := by
  have h : pure (support A) := by
    intro i hi
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
    exact ha v i hv
  apply Nat.dvd_antisymm
  · unfold period
    exact Finset.lcm_dvd fun v _ => (dividing (ha v)).mpr fun i hi =>
      dvd_prod_of_mem _ (sub_support A v hi)
  apply (dividing h).mpr
  intro i hi
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
  exact (dvd_prod_of_mem (fun x : ℕ => x) hv).trans
    (Finset.dvd_lcm (f:=fun v => modP (A v)) (mem_univ v))

lemma grouped {R : ℕ} {S : Finset (Finset ℕ)} (hs : S ⊆ R.primesLE.powerset) :
    ∑ A∈domain S,1/(modP (support A):ℝ) ≤ ∏ p∈R.primesLE, (1+256/(p:ℝ)) := by
  have h (A : Assignment) (ha : A∈domain S) : support A ∈ R.primesLE.powerset :=
    mem_powerset.mpr (support_sub (dom_iff.mpr fun v => hs (dom_iff.mp ha v)))
  rw [← sum_fiberwise_of_maps_to h,prod_one_add]
  apply sum_le_sum
  intro T _
  have eq (A : Assignment) (ha : A∈(domain S).filter (fun A => support A=T)) :
      1/(modP (support A):ℝ) = 1/(modP T:ℝ) := by rw [(mem_filter.mp ha).2]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,prod_div_distrib,prod_const,
    ← Nat.cast_prod,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast support_count S T) (by positivity)

end
end Barycenter.Cube

-- CubeMass
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
open Triple

lemma harmonic_bound {R : ℕ} {S : Finset (Finset ℕ)} (hR : 16 ≤ R) (hs : S ⊆ R.primesLE.powerset) :
    ∑ A∈domain S,1/(modP (support A):ℝ) ≤ Real.exp 4352*(log R)^256 := by
  refine (grouped hs).trans ?_
  have hh := BV.crude hR le_rfl
  have hp : 0 < log R := log_pos (by exact_mod_cast (show 1 < R by omega))
  calc
    _ ≤ ∏ p∈R.primesLE,Real.exp (256/(p:ℝ)) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => ?_)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (256 * ∑ p∈R.primesLE,1/(p:ℝ)) := by
      rw [← Real.exp_sum,mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ Real.exp (4352+256*log (log R)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [Real.exp_add,show (256:ℝ)=((256:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]

def nice (R z : ℕ) (S : Finset (Finset ℕ)) (B D : Finset ℕ → ℕ) :=
  ∀ T∈S, T∈R.primesLE.powerset ∧ B T*D T = modP T ∧
    0 < B T ∧ 0 < D T ∧ (B T).Coprime (D T) ∧ rough (D T) z ∧ modP T ≤ R

def sieveFn (S : Finset (Finset ℕ)) (B D : Finset ℕ → ℕ) (c : Finset ℕ → ℝ) (H n : ℕ) :=
  ∑ T∈S,c T * (hit (B T) H n * residual (D T) H n)
def cubeMass (N : ℕ) (f : ℕ → ℝ) :=
  ∑ x∈block N, ∏ v : Vertex,f (atV x v)

lemma assign_full {S : Finset (Finset ℕ)} {R z N : ℕ} {B D : Finset ℕ → ℕ}
    (h : nice R z S B D) (hz : 0 < z) (hs : 6000*z*(R^8)^2 ≤ N)
    (H : ℕ) {A : Assignment} (ha : A ∈ domain S) :
    |∑ x∈block N, ∏ v : Vertex, hit (B (A v)) H (atV x v) * residual (D (A v)) H (atV x v)| ≤
      256*(N:ℝ)^6/(z*(modP (support A)):ℝ) := by
  let b := B ∘ A
  let d := D ∘ A
  have h₀ (v : Vertex) := h (A v) (dom_iff.mp ha v)
  have hb (v : Vertex) : 0 < b v := (h₀ v).2.2.1
  have hd (v : Vertex) : 0 < d v := (h₀ v).2.2.2.1
  have hc (v : Vertex) : (b v).Coprime (d v) := (h₀ v).2.2.2.2.1
  have he : combined b d = modP (support A) := by
    rw [← lcm_support A (fun v => all_pure (h₀ v).1)]
    exact congrArg period (funext fun v => (h₀ v).2.1)
  have hm : combined b d ≤ R^8 := by
    have hp := prod_le_prod₀ (s:=univ) (fun _ _ => Nat.zero_le _) (fun v _ => (h₀ v).2.2.2.2.2.2)
    rw [prod_const,card_univ,v_card] at hp
    refine (Nat.le_of_dvd (prod_pos fun v _ => mod_pos (all_pure (h₀ v).1)) ?_).trans hp
    rw [he,← lcm_support A (fun v => all_pure (h₀ v).1)]
    exact period_dvd _
  have hv := prod_saving hb hz H (univ.erase base) (by simp) hd hc (h₀ base).2.2.2.2.2.1
    (le_trans (by gcongr : 6000*z*(combined b d)^2 ≤ 6000*z*(R^8)^2) hs)
  have hcard : (univ.erase base).card=7 := by rw [card_erase_of_mem (mem_univ _),card_univ,v_card]
  have hg (v : Vertex) : v=base ∨ v∈univ.erase base := by by_cases h : v=base <;> simp [h]
  rw [he,hcard,show (2:ℝ)^(7+1:ℕ)=256 by norm_num] at hv
  simpa only [prodWeight,hg,ite_true,b,d,Function.comp_apply] using hv

end
end Barycenter.Cube

-- CubeSieve
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
open Triple

lemma mass_expansion (S : Finset (Finset ℕ)) (B D : Finset ℕ → ℕ) (c : Finset ℕ → ℝ) (H N : ℕ) :
    cubeMass N (sieveFn S B D c H) =
      ∑ A∈domain S,(∏ v : Vertex,c (A v)) * ∑ x∈block N, ∏ v : Vertex,
        hit (B (A v)) H (atV x v) * residual (D (A v)) H (atV x v) := by
  unfold cubeMass sieveFn
  simp_rw [Finset.prod_univ_sum,prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [mul_sum]

theorem sieve_cube {S : Finset (Finset ℕ)} {R z N : ℕ} {B D : Finset ℕ → ℕ}
    (h : nice R z S B D) (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*(R^8)^2 ≤ N)
    {c : Finset ℕ → ℝ} {C : ℝ} (hc : ∀ T∈S, |c T| ≤ C) (H : ℕ) :
    |cubeMass N (sieveFn S B D c H)| ≤
      C^8 * (256*(N:ℝ)^6/z) * (Real.exp 4352*(log R)^256) := by
  have h₀ : S ⊆ R.primesLE.powerset := fun T ht => (h T ht).1
  have he (A : Assignment) (ha : A ∈ domain S) :
      |(∏ v : Vertex,c (A v)) * ∑ x∈block N, ∏ v : Vertex,
        hit (B (A v)) H (atV x v) * residual (D (A v)) H (atV x v)| ≤
        C^8 * (256*(N:ℝ)^6/z) * (1/(modP (support A):ℝ)) := by
    have hv : |∏ v : Vertex,c (A v)| ≤ C^8 := by
      rw [Finset.abs_prod]
      have he := prod_le_prod₀ (s:=univ) (fun _ _ => abs_nonneg _)
        (fun v _ => hc (A v) (dom_iff.mp ha v))
      rwa [prod_const,card_univ,v_card] at he
    rw [abs_mul]
    refine (mul_le_mul hv (assign_full h hz hs H ha) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [mass_expansion]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_bound hR h₀) (by positivity)

end
end Barycenter.Cube

-- CubeExpand
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

abbrev PairNat := ℕ × ℕ
def pairs (N : ℕ) := range N ×ˢ range N
def choose (x : PairNat) (b : Bool) := if b then x.2 else x.1
def coords (u : PairNat × PairNat × PairNat) : Point := fun c =>
  choose (![u.1,u.2.1,u.2.2] c.1) c.2
def readPair (x : Point) (i : Axis) := (x (i,false),x (i,true))
def readAll (x : Point) := (readPair x 0,readPair x 1,readPair x 2)

lemma read_left (u : PairNat × PairNat × PairNat) : readAll (coords u) = u := rfl
lemma read_right (x : Point) : coords (readAll x) = x := by
  funext c
  obtain ⟨i,b⟩ := c
  fin_cases i <;> cases b <;> rfl

lemma mem_read {N : ℕ} (x : Point) :
    readAll x ∈ pairs N ×ˢ pairs N ×ˢ pairs N ↔ x∈block N := by
  simp only [readAll,readPair,pairs,mem_product,mem_range,block_mem]
  constructor
  · intro h c
    obtain ⟨i,b⟩ := c
    fin_cases i <;> cases b <;> simp_all
  intro h
  exact ⟨⟨h _,h _⟩,⟨h _,h _⟩,h _,h _⟩

lemma block_eq (N : ℕ) (f : Point → ℝ) :
    ∑ x∈block N,f x = ∑ a∈pairs N,∑ b∈pairs N,∑ c∈pairs N, f (coords (a,b,c)) := by
  rw [show (∑ a∈pairs N,∑ b∈pairs N,∑ c∈pairs N, f (coords (a,b,c))) =
      ∑ u∈pairs N ×ˢ pairs N ×ˢ pairs N, f (coords u) by simp_rw [sum_product]]
  apply sum_bij' (fun x _ => readAll x) (fun u _ => coords u)
  · exact fun x h => (mem_read x).mpr h
  · intro u h
    rw [← mem_read,read_left]
    exact h
  · exact fun x _ => read_right x
  · exact fun u _ => read_left u
  intro x _
  rw [read_right]

def row1 (f : ℕ → ℝ) (x : PairNat) (j k : ℕ) :=
  f (x.1+j+k)*f (x.2+j+k)
def row2 (f : ℕ → ℝ) (x y : PairNat) (k : ℕ) :=
  row1 f x y.1 k * row1 f x y.2 k

def vertices (a b c : Bool) : Vertex := ![a,b,c]
lemma prod_eight (F : Vertex → ℝ) :
    ∏ v : Vertex,F v =
    ((F (vertices false false false) * F (vertices true false false)) *
      (F (vertices false true false) * F (vertices true true false))) *
    ((F (vertices false false true) * F (vertices true false true)) *
      (F (vertices false true true) * F (vertices true true true))) := by
  let g := fun u : Bool × Bool × Bool => vertices u.1 u.2.1 u.2.2
  let r := fun v : Vertex => (v 0,v 1,v 2)
  have hh : ∏ v : Vertex,F v = ∏ u : Bool × Bool × Bool, F (g u) := by
    apply prod_bij' (fun v _ => r v) (fun u _ => g u) (by simp) (by simp)
    · intro v _
      funext i
      fin_cases i <;> rfl
    · exact fun _ _ => rfl
    intro v _
    have he : g (r v)=v := by funext i; fin_cases i <;> rfl
    rw [he]
  rw [hh]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,g]
  ring

lemma expand_cube (f : ℕ → ℝ) (N : ℕ) :
    cubeMass N f = ∑ x∈pairs N,∑ y∈pairs N,(∑ k∈range N,row2 f x y k)^2 := by
  rw [cubeMass,block_eq]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [pairs,sum_product,sq,sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [prod_eight]
  simp [atV,Fin.sum_univ_three,coords,vertices,choose,row2,row1]

end
end Barycenter.Cube

-- CubeCS
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

lemma cs {ι : Type} (S : Finset ι) (A X : ι → ℝ) (L : ℝ) (h : ∀ i∈S, |A i| ≤ L) :
    (∑ i∈S,A i*X i)^2 ≤ S.card*L^2*(∑ i∈S,(X i)^2) := by
  refine (sum_mul_sq_le_sq_mul_sq S A X).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i hi) _

def doubled (W : ℕ → ℕ → ℝ) (x : PairNat) (j : ℕ) := W x.1 j * W x.2 j

def corr (N : ℕ) (A B C : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :=
  ∑ y∈pairs N,A y.1 y.2 * ∑ i∈range N, B i y.2 * C i y.1 * f (i+y.1+y.2)

def corr1 (N : ℕ) (B C : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :=
  ∑ u∈pairs N ×ˢ range N,doubled B u.1 u.2 *
    ∑ j∈range N,doubled C u.1 j * row1 f u.1 j u.2

def corr2 (N : ℕ) (C : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :=
  ∑ u∈pairs N ×ˢ pairs N,(doubled C u.1 u.2.1 * doubled C u.1 u.2.2) *
    ∑ k∈range N,row2 f u.1 u.2 k

def uniform (N : ℕ) (A : ℕ → ℕ → ℝ) (L : ℝ) :=
  ∀ i∈range N, ∀ j∈range N, |A i j| ≤ L

lemma pair_card (N : ℕ) : (pairs N).card=N^2 := by simp [pairs,pow_two]

lemma double_bound {N : ℕ} {B : ℕ → ℕ → ℝ} {L : ℝ} (h : uniform N B L)
    (x : PairNat) (hx : x∈pairs N) (k : ℕ) (hk : k∈range N) : |doubled B x k| ≤ L^2 := by
  rw [doubled,abs_mul,sq]
  have h₁ := h _ (mem_product.mp hx).1 _ hk
  exact mul_le_mul h₁ (h _ (mem_product.mp hx).2 _ hk) (abs_nonneg _) ((abs_nonneg _).trans h₁)

lemma expand_sq {ι : Type} (S : Finset ι) (g : ι → ℝ) :
    (∑ i∈S,g i)^2 = ∑ x∈S ×ˢ S,g x.1*g x.2 := by
  rw [sq,sum_mul,sum_product]
  simp_rw [mul_sum]

lemma cs₁ {N : ℕ} {A : ℕ → ℕ → ℝ} {L : ℝ} (h : uniform N A L)
    (B C : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    corr N A B C f ^ 2 ≤ (N:ℝ)^2*L^2*corr1 N B C f := by
  have hu (y : PairNat) (hy : y∈pairs N) := h _ (mem_product.mp hy).1 _ (mem_product.mp hy).2
  have he := cs (pairs N) (fun y => A y.1 y.2)
    (fun y => ∑ i∈range N, B i y.2 * C i y.1 * f (i+y.1+y.2)) L hu
  rw [pair_card,Nat.cast_pow] at he
  refine he.trans_eq ?_
  congr 1
  simp_rw [expand_sq]
  rw [sum_comm,corr1]
  conv_rhs => rw [sum_product]
  apply sum_congr rfl
  intro x _
  rw [pairs,sum_product,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold row1 doubled
  ring

lemma cs₂ {N : ℕ} {B : ℕ → ℕ → ℝ} {L : ℝ} (h : uniform N B L)
    (C : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    corr1 N B C f ^ 2 ≤ (N:ℝ)^3*(L^2)^2*corr2 N C f := by
  have hu (u : PairNat × ℕ) (hu : u∈pairs N ×ˢ range N) :=
    double_bound h _ (mem_product.mp hu).1 _ (mem_product.mp hu).2
  have he := cs (pairs N ×ˢ range N) (fun u => doubled B u.1 u.2)
    (fun u => ∑ j∈range N,doubled C u.1 j * row1 f u.1 j u.2) (L^2) hu
  rw [card_product,pair_card,card_range,Nat.cast_mul,Nat.cast_pow,← pow_succ] at he
  refine he.trans_eq ?_
  congr 1
  simp_rw [expand_sq]
  rw [sum_product,corr2,sum_product]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold row2
  ring

lemma cs₃ {N : ℕ} {C : ℕ → ℕ → ℝ} {L : ℝ} (h : uniform N C L)
    (f : ℕ → ℝ) :
    corr2 N C f ^ 2 ≤ (N:ℝ)^4*((L^2)^2)^2*cubeMass N f := by
  have hu (u : PairNat × PairNat) (hu : u∈pairs N ×ˢ pairs N) :
      |doubled C u.1 u.2.1 * doubled C u.1 u.2.2| ≤ (L^2)^2 := by
    obtain ⟨hx,hy⟩ := mem_product.mp hu
    rw [abs_mul,sq (L^2)]
    exact mul_le_mul (double_bound h _ hx _ (mem_product.mp hy).1)
      (double_bound h _ hx _ (mem_product.mp hy).2) (abs_nonneg _) (sq_nonneg _)
  have he := cs (pairs N ×ˢ pairs N) (fun u => doubled C u.1 u.2.1 * doubled C u.1 u.2.2)
    (fun u => ∑ k∈range N,row2 f u.1 u.2 k) ((L^2)^2) hu
  rw [card_product,pair_card,Nat.cast_mul,Nat.cast_pow,← pow_add,sum_product,sum_product] at he
  rw [expand_cube,corr2,sum_product]
  exact he

end
end Barycenter.Cube

-- CubeWeighted
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

theorem box_bound {N : ℕ} {A B C : ℕ → ℕ → ℝ} {X Y Z : ℝ}
    (ha : uniform N A X) (hb : uniform N B Y) (hc : uniform N C Z) (f : ℕ → ℝ) :
    corr N A B C f ^ 8 ≤ (N:ℝ)^18*(X*Y*Z)^8*cubeMass N f := by
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) (cs₁ ha B C f) 2
  rw [mul_pow] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (cs₂ hb C f) (sq_nonneg _))
  have h₃ := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  rw [mul_pow,mul_pow _ (corr2 N C f)] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cs₃ hc f) (sq_nonneg _)) (sq_nonneg _))
  exact (by ring : corr N A B C f ^ 8 = ((corr N A B C f ^ 2)^2)^2).le.trans
    (h₄.trans_eq (by ring))

theorem weighted_sieve {N R z : ℕ} {A B C : ℕ → ℕ → ℝ} {X Y Z : ℝ}
    (ha : uniform N A X) (hb : uniform N B Y) (hc : uniform N C Z)
    {S : Finset (Finset ℕ)} {b d : Finset ℕ → ℕ} (h : nice R z S b d)
    (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*(R^8)^2 ≤ N)
    {c : Finset ℕ → ℝ} {L : ℝ} (hl : ∀ T∈S, |c T| ≤ L) (H : ℕ) :
    corr N A B C (sieveFn S b d c H) ^ 8 ≤
      (N:ℝ)^24*(X*Y*Z*L)^8*(256*Real.exp 4352)*(log R)^256/z := by
  refine (box_bound ha hb hc _).trans ?_
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (sieve_cube h hz hR hs hl H))
    (by positivity)).trans_eq (by ring)

end
end Barycenter.Cube

-- CubeDiscrepancy
namespace Barycenter.Cube
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

def discrepancy (N : ℕ) (A B C : ℕ → ℕ → ℝ) (H b d : ℕ) :=
  corr N A B C (fun n => hit b H n * residual d H n)

lemma corr_linear (N : ℕ) (A B C : ℕ → ℕ → ℝ)
    (S : Finset (Finset ℕ)) (b d : Finset ℕ → ℕ) (c : Finset ℕ → ℝ) (H : ℕ) :
    corr N A B C (sieveFn S b d c H) =
      ∑ T∈S,c T * discrepancy N A B C H (b T) (d T) := by
  unfold corr sieveFn discrepancy
  simp only [corr,mul_sum]
  simp_rw [sum_comm (s:=range N) (t:=S)]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  ring

theorem total_discrepancy {N R z : ℕ} {A B C : ℕ → ℕ → ℝ} {X Y Z : ℝ}
    (ha : uniform N A X) (hb : uniform N B Y) (hc : uniform N C Z)
    {S : Finset (Finset ℕ)} {b d : Finset ℕ → ℕ} (h : nice R z S b d)
    (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*(R^8)^2 ≤ N) (H : ℕ) :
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
  have ht := weighted_sieve ha hb hc h hz hR hs hl H
  simpa only [corr_linear,he,mul_one] using ht

end
end Barycenter.Cube
#print axioms Barycenter.Cube.cancel_period
#print axioms Barycenter.Cube.shared_period
#print axioms Barycenter.Cube.cycle_saving
#print axioms Barycenter.Cube.mixed_saving
#print axioms Barycenter.Cube.prod_saving
#print axioms Barycenter.Cube.grouped
#print axioms Barycenter.Cube.sieve_cube
#print axioms Barycenter.Cube.expand_cube
#print axioms Barycenter.Cube.box_bound
#print axioms Barycenter.Cube.weighted_sieve
#print axioms Barycenter.Cube.total_discrepancy
