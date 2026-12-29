-- Local conditions, residue-wise Fourier approximation and small sieve.
-- Partial result. Compile FourthSieve first.
import FourthSieve

-- LocalHoles
namespace Barycenter.LocalFourth
open Finset Real Filter Triple Sifting Weigh
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def Clean (m y : ℕ) := m%2=0 ∧ y%2=0 ∧ (m%3=0 ∨ m%3=y%3)
def extra (m y l : ℕ) := (y+(l-m%l))%l
def holes (m y : ℕ) (S : SetN) (l : ℕ) :=
  if l∈S then insert (extra m y l) (banned m y l) else banned m y l

lemma extra_iff {l : ℕ} (hl : 0 < l) (m y q : ℕ) :
    q%l=extra m y l ↔ m+q ≡ y [MOD l] := by
  have he : m+(y+(l-m%l)) ≡ y [MOD l] := by
    have hh : m ≡ m%l [MOD l] := (Nat.mod_modEq _ _).symm
    refine (hh.add_right _).trans ?_
    rw [show m%l+(y+(l-m%l))=y+l by have := Nat.mod_lt m hl; omega]
    simp [Nat.ModEq]
  change q ≡ y+(l-m%l) [MOD l] ↔ _
  exact ⟨fun h => (h.add_left m).trans he,fun h => Nat.ModEq.add_left_cancel' _ (h.trans he.symm)⟩

lemma clean_three {m y : ℕ} (h : Clean m y) : goodResidues m y :=
  ⟨h.1,h.2.1,h.2.2.imp_right Or.inr⟩

lemma holes_bound (m y : ℕ) (S : SetN) (l : ℕ) : (holes m y S l).card ≤ 4 := by
  unfold holes
  split
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ (banned_bound m y l))
  exact (banned_bound m y l).trans (by decide)

lemma holes_ok {m y : ℕ} (h : Clean m y) (S : SetN) {V : SetN} (hv : pure V) :
    Ok (holes m y S) V := by
  intro l hl
  have hp := hv l hl
  have he := banned_ok (clean_three h) l l (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩)
  by_cases hs : l∈S
  · by_cases hu : l ≤ 3
    · have hm : extra m y l ∈ banned m y l := by
        unfold extra banned
        have := hp.two_le
        rcases (show l=2 ∨ l=3 by omega) with rfl|rfl
        · simp [h.1,h.2.1]
        rcases h.2.2 with hf|hf
        · simp only [mem_insert,mem_singleton];omega
        simp only [mem_insert,mem_singleton];omega
      simpa [holes,hs,insert_eq_of_mem hm] using he
    have h₁ : 4 < l := by
      have h₂ : l≠4 := by rintro rfl;norm_num at hp
      omega
    refine ⟨hp,?_,(holes_bound _ _ _ _).trans_lt h₁⟩
    intro b hb
    simp only [holes,hs,ite_true,mem_insert] at hb
    rcases hb with rfl|hb
    · exact Nat.mod_lt _ hp.pos
    exact he.2.1 _ hb
  simpa [holes,hs] using he

lemma holes_facts (m y l q : ℕ) (S : SetN) (hl : 0 < l) :
    q%l ∉ holes m y S l ↔ q%l∉banned m y l ∧ (l∈S → ¬m+q ≡ y [MOD l]) := by
  by_cases hs : l∈S
  · simp only [holes,hs,ite_true,mem_insert,extra_iff hl,not_or,true_implies,and_comm]
  simp [holes,hs]

end
end Barycenter.LocalFourth

-- LocalProgression
namespace Barycenter.LocalFourth
open Finset Real Filter Triple Sifting Weigh
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def subprogression (B : ℕ → SetN) (V : SetN) (u t d r : ℕ) :=
  Pool (u+t+1) d r B V \ Pool (u+1) d r B V

lemma subprogression_iff {B : ℕ → SetN} {V : SetN} {u t d r q : ℕ} :
    q∈subprogression B V u t d r ↔
      q∈segment t u ∧ q ≡ r [MOD d] ∧ ∀ l∈V,q%l∉B l := by
  rw [subprogression,Finset.mem_sdiff,Pool,Pool,mem_filter,mem_filter,mem_range,mem_range,Triple.segment,mem_Ioc]
  constructor
  · rintro ⟨⟨hh,he,hg⟩,hn⟩
    exact ⟨⟨by by_contra! h; exact hn ⟨by omega,he,hg⟩,by omega⟩,he,hg⟩
  rintro ⟨⟨h₁,h₂⟩,he,hg⟩
  exact ⟨⟨by omega,he,hg⟩,fun h => by have := h.1;omega⟩

lemma interval_estimate {u t z d : ℕ} {B : ℕ → SetN} {V : SetN} (r : ℕ)
    (hz : 2 ≤ z) (hd : 0 < d) (h₁ : t ≤ u) (h₂ : u ≤ 12*t) (hs : d*z^88 ≤ t)
    (hb : Ok B V) (hv : ∀ l∈V,l≤z) (hc : ∀ l∈V,d.Coprime l) (hw : ∀ l,(B l).card ≤ 4) :
    (3/4:ℝ)*t*((dens B V:ℝ)/d) ≤ (subprogression B V u t d r).card ∧
    ((subprogression B V u t d r).card:ℝ) ≤ (5/4:ℝ)*t*((dens B V:ℝ)/d) := by
  let W := dens B V / d
  have hctrl := full_control B z _ hz hb hv (fun l _ => hw l)
  have e (N : ℕ) (hn : t≤N) :
      256 * |((Pool N d r B V).card : ℚ) - (N:ℚ)*W| ≤ (N:ℚ)*W := by
    have hh : d*z^80*(z^2)^4 ≤ N := by rw [← pow_mul,mul_assoc,← pow_add]; exact hs.trans hn
    have hu := (hctrl 4 N d r hd hc hh).2
    rw [show (N:ℚ)*W=mainTerm N d B V by unfold W mainTerm Sifting.dens; ring]
    norm_num [Sifting.err] at hu ⊢
    exact hu
  have h₀ : 0 ≤ W := div_nonneg (dens_bounds hb).1 (by positivity)
  have he : (u:ℚ) ≤ 12*t := by exact_mod_cast h₂
  have ht : (1:ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t from
    (show 0 < d*z^88 by positivity).trans_le hs)
  have hsub : Pool (u+1) d r B V ⊆ Pool (u+t+1) d r B V := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  have hq : (3/4:ℚ)*t*W ≤ ((subprogression B V u t d r).card:ℚ) ∧
      ((subprogression B V u t d r).card:ℚ) ≤ (5/4:ℚ)*t*W := by
    have e₁ := e (u+1) (by omega)
    have e₂ := e (u+t+1) (by omega)
    rw [subprogression,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
    push_cast at e₁ e₂
    have ha := mul_le_mul_of_nonneg_right he h₀
    have hb' := mul_le_mul_of_nonneg_right ht h₀
    generalize ((Pool (u+1) d r B V).card:ℚ)=a at *
    generalize ((Pool (u+t+1) d r B V).card:ℚ)=b at *
    constructor <;> linarith only [e₁,e₂,ha,hb',h₀,le_abs_self (a-(u+1)*W),
      neg_le_abs (a-(u+1)*W),le_abs_self (b-(u+t+1)*W),neg_le_abs (b-(u+t+1)*W)]
  unfold W at hq
  have hh := And.intro ((Rat.cast_le (K:=ℝ)).mpr hq.1) ((Rat.cast_le (K:=ℝ)).mpr hq.2)
  push_cast at hh
  exact hh

end
end Barycenter.LocalFourth

-- LocalCell
namespace Barycenter.LocalFourth
open Finset Real Filter Triple Sifting Weigh
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def admissible (m y z q : ℕ) := ∀ l∈z.primesLE, q%l∉banned m y l
def modelWeight (m y z q : ℕ) := Barycenter.Cube.test (admissible m y z q)
def cell (u t m y z : ℕ) : Mass := measured (Triple.segment t u) (modelWeight m y z)
  (by intro i _;unfold modelWeight Barycenter.Cube.test;split <;> norm_num)
  (fun i => m+i) y ∅
def eligible (u t m y z : ℕ) (S U : SetN) :=
  (Triple.segment t u).filter fun i => admissible m y z i ∧ validHit y (m+i) S U

lemma cell_card (u t m y z : ℕ) (S U : SetN) :
    (cell u t m y z).val S U = ((eligible u t m y z S U).card:ℝ) := by
  simp only [cell,measured,empty_union,modelWeight,Barycenter.Cube.test_mul]
  conv_rhs => rw [← nsmul_one,← sum_const,eligible,sum_filter]
  apply sum_congr rfl
  intro i _
  unfold Barycenter.Cube.test
  split <;> simp_all

variable {u t m y z : ℕ} {S U : SetN}

lemma removed_iff (hs : S ⊆ z.primesLE) (q : ℕ) :
    (∀ l∈z.primesLE,q%l ∉ holes m y S l) ↔
      (admissible m y z q ∧ ∀ l∈S, ¬m+q ≡ y [MOD l]) := by
  have hh (l : ℕ) (hl : l∈z.primesLE) := holes_facts m y l q S (Nat.mem_primesLE.mp hl).2.pos
  constructor
  · intro h
    exact ⟨fun l hl => ((hh l hl).mp (h l hl)).1,
      fun l hl => ((hh l (hs hl)).mp (h l (hs hl))).2 hl⟩
  intro h l hl
  exact (hh l hl).mpr ⟨h.1 l hl,h.2 l⟩

lemma cell_progression (hs : S ⊆ z.primesLE) (hu : U ⊆ z.primesLE)
    {r : ℕ} (hr : r∈eligible u t m y z S U) :
    eligible u t m y z S U =
      subprogression (holes m y S) (z.primesLE \ U) u t (modP U) r := by
  have hp : pure U := fun l hl => (Nat.mem_primesLE.mp (hu hl)).2
  obtain ⟨_,hr₁,hr₂,hr₃⟩ := mem_filter.mp hr
  have hr' := (removed_iff hs r).mpr ⟨hr₁,hr₂⟩
  ext q
  rw [eligible,mem_filter,subprogression_iff]
  constructor
  · rintro ⟨hq,hq₁,hq₂,hq₃⟩
    have he := (removed_iff hs q).mpr ⟨hq₁,hq₂⟩
    refine ⟨hq,(force_iff hp q r).mp ⟨by simp,?_⟩,
      fun l hl => he l (mem_sdiff.mp hl).1⟩
    intro l hl
    exact Nat.ModEq.add_left_cancel' m ((hq₃ l hl).trans (hr₃ l hl).symm)
  rintro ⟨hq,hf,hg⟩
  have he := ((force_iff hp q r).mpr hf).2
  have hv : ∀ l∈z.primesLE,q%l ∉ holes m y S l := by
    intro l hl
    by_cases h₁ : l∈U
    · rw [show q%l=r%l from he l h₁]
      exact hr' l hl
    exact hg l (mem_sdiff.mpr ⟨hl,h₁⟩)
  have hh := (removed_iff hs q).mp hv
  exact ⟨hq,hh.1,hh.2,fun l hl => ((he l hl).add_left m).trans (hr₃ l hl)⟩

end
end Barycenter.LocalFourth

-- LocalFactor
namespace Barycenter.LocalFourth
open Finset Real Filter Triple Sifting Weigh
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

variable {u t m y z D : ℕ} {S U P : SetN}

lemma prime_disjoint (hs : S ⊆ z.primesLE) (l : ℕ) (hl : l∈z.primesLE \ S) :
    (modP S).Coprime l := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  exact (Nat.coprime_primes (Nat.mem_primesLE.mp (hs hi)).2
    (Nat.mem_primesLE.mp (mem_sdiff.mp hl).1).2).mpr
      (by rintro rfl; exact (mem_sdiff.mp hl).2 hi)

lemma valid_pure (z : ℕ) (U : SetN) : pure (z.primesLE \ U) :=
  fun _ hi => (Nat.mem_primesLE.mp (mem_sdiff.mp hi).1).2

def ratio (m y z : ℕ) (S U : SetN) :=
  (dens (holes m y S) (z.primesLE \ U) : ℝ)/(modP U:ℝ)

lemma cell_est (hc : Clean m y) (hz : 2 ≤ z) (ht : t ≤ u) (ht' : u ≤ 12*t)
    (hsize : modP U * z^88 ≤ t) (hs : S ⊆ z.primesLE) (hu : U ⊆ z.primesLE)
    {r : ℕ} (hr : r∈eligible u t m y z S U) :
    3/4*t*ratio m y z S U ≤ (cell u t m y z).val S U ∧
    (cell u t m y z).val S U ≤ 5/4*t*ratio m y z S U := by
  have hp : pure U := fun l hl => (Nat.mem_primesLE.mp (hu hl)).2
  rw [cell_card,cell_progression hs hu hr]
  exact interval_estimate r hz (mod_pos hp) ht ht' hsize (holes_ok hc S (valid_pure z U))
    (fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).1)
    (prime_disjoint hu) (holes_bound m y S)

lemma new_factor {l : ℕ} (hc : Clean m y) (hl : l∈z.primesLE) (hn : l∉U) (hh : 64 < l) :
    (5/4:ℝ)*t*ratio m y z S (insert l U) ≤ rate l*(3/4*t*ratio m y z S U) := by
  let V := z.primesLE \ insert l U
  have he : z.primesLE \ U = insert l V := by
    ext i
    simp only [V,Finset.mem_sdiff,mem_insert]
    by_cases h : i=l
    · subst i; simp [hl,hn]
    tauto
  have hn' : l∉V := by simp [V]
  let B := holes m y S
  have hs : dens B (z.primesLE \ U) = (1-((B l).card:ℚ)/l)*dens B V := by
    rw [he]
    exact prod_insert hn'
  have hq : 0 ≤ (dens B V:ℝ) := by
    exact_mod_cast (dens_bounds (holes_ok hc S (valid_pure z (insert l U)))).1
  have hh' : (64:ℝ) < l := by exact_mod_cast hh
  have h₁ : ((B l).card:ℝ) ≤ 4 := by exact_mod_cast holes_bound m y S l
  have h₂ : 1/2 ≤ 1-((B l).card:ℝ)/l := by
    have h₃ : ((B l).card:ℝ)/l ≤ 1/2 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < l)]
      linarith
    linarith
  unfold ratio rate
  rw [show modP (insert l U)=l*modP U from prod_insert hn,Nat.cast_mul,hs,
    Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have hp := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (t:ℝ)*(dens B V:ℝ)/l/modP U by positivity)
  change 5/4*t*((dens B V:ℝ)/(l*(modP U:ℝ))) ≤ _
  simp only [div_eq_mul_inv,mul_inv_rev] at hp ⊢
  have hv : 0 ≤ (t:ℝ)*(dens B V:ℝ)*(l:ℝ)⁻¹*(modP U:ℝ)⁻¹ := by positivity
  linarith

end
end Barycenter.LocalFourth

-- LocalSieve
namespace Barycenter.LocalFourth
open Finset Real Filter Triple Sifting Weigh
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
variable {u t m y z D : ℕ} {S U P : SetN}

theorem cell_good (hc : Clean m y) (hz : 2 ≤ z) (ht : t ≤ u) (ht' : u ≤ 12*t)
    (hsize : D * z^89 ≤ t) (hp : P ⊆ z.primesLE) :
    Good (cell u t m y z) P D := by
  intro S U hs hu _ hm l hl _ hn hh
  have h₁ := hs.trans hp
  have h₂ := hu.trans hp
  have h₃ := hp hl
  have h₄ := insert_subset h₃ h₂
  by_cases he : (eligible u t m y z S (insert l U)).Nonempty
  · obtain ⟨r,hr⟩ := he
    have hr' : r∈eligible u t m y z S U := by
      obtain ⟨h,ha,hb,hf⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨h,ha,hb,fun i hi => hf i (mem_insert_of_mem hi)⟩
    have h₅ : modP U * z^88 ≤ t := le_trans
      (Nat.mul_le_mul hm (Nat.pow_le_pow_right (by omega) (by decide : 88≤89))) hsize
    have h₆ : modP (insert l U) * z^88 ≤ t := by
      rw [show modP (insert l U) = l * modP U from prod_insert hn]
      refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mem_primesLE.mp h₃).1 hm)) ?_
      rw [mul_comm z D,mul_assoc,← pow_succ']
      exact hsize
    have e₁ := (cell_est hc hz ht ht' h₅ h₁ h₂ hr').1
    have e₂ := (cell_est hc hz ht ht' h₆ h₁ h₄ hr).2
    exact e₂.trans ((new_factor hc h₃ hn hh).trans
      (mul_le_mul_of_nonneg_left e₁ (by unfold rate; positivity)))
  rw [cell_card,not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  exact mul_nonneg (by unfold rate; positivity) ((cell u t m y z).pos S U)

lemma cell_empty (hs : S ⊆ z.primesLE) :
    eligible u t m y z S ∅ = subprogression (holes m y S) z.primesLE u t 1 0 := by
  ext q
  rw [eligible,mem_filter,subprogression_iff,removed_iff hs]
  simp [validHit,Nat.ModEq,Nat.mod_one]

theorem cell_lower (hc : Clean m y) (hz : 16 ≤ z) (ht : t ≤ u) (ht' : u ≤ 12*t)
    (hsize : z^88 ≤ t) (hp : P ⊆ z.primesLE) :
    (t:ℝ)/(7200*(log z)^4) ≤ (cell u t m y z).val P ∅ := by
  have hok := holes_ok hc P (show pure z.primesLE from fun _ h => (Nat.mem_primesLE.mp h).2)
  rw [cell_card,cell_empty hp]
  have hi := (interval_estimate (z:=z) 0 (by omega) (by decide : 0<1) ht ht'
    (by simpa using hsize) hok (fun _ h => (Nat.mem_primesLE.mp h).1)
    (by simp) (holes_bound m y P)).1
  rw [Nat.cast_one,div_one] at hi
  refine le_trans ?_ hi
  rw [show (t:ℝ)/(7200*(log z)^4)=3/4*t*(1/(5400*(log z)^4)) by ring]
  exact mul_le_mul_of_nonneg_left (density_floor hz hok (holes_bound m y P)) (by positivity)

end
end Barycenter.LocalFourth

-- LocalSection
namespace Barycenter.LocalFourth
open Finset Real Filter Triple Sifting Weigh
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped ComplexConjugate


lemma frequency_any {M d : ℕ} (hm : 0 < M) :
    ∑ a∈Icc 1 M,e ((a:ℝ)/M*d) = if M ∣ d then (M:ℂ) else 0 := by
  let x := e ((1:ℝ)/M*d)
  have he : ∑ a∈Icc 1 M,e ((a:ℝ)/M*d) = ∑ a∈Icc 1 M,x^a := by
    apply sum_congr rfl
    intro a _
    dsimp only [x]
    rw [e_pow]
    congr 1
    ring
  rw [he]
  have hh := rat_char (d:=d) (a:=1) hm (by simp)
  rw [Int.cast_one] at hh
  split
  next h =>
    have hx : x=1 := hh.mpr h
    simp [hx]
  next h =>
    have hx : x≠1 := fun he => h (hh.mp he)
    have hp : x^M = 1 := by
      dsimp only [x]
      rw [e_pow,show (1:ℝ)/M*d*M=d by field_simp]
      simp
    rw [cycle_cut hp hx M]
    simp

lemma frequency_select {d i r : ℕ} (hd : 0 < d) (hr : r ≤ i) :
    ∑ a∈Icc 1 d,e ((a:ℝ)/d*i)*conj (e ((a:ℝ)/d*r)) =
      if i ≡ r [MOD d] then (d:ℂ) else 0 := by
  have h : i ≡ r [MOD d] ↔ d ∣ i-r := Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hr)
  simp only [h]
  rw [← frequency_any hd]
  apply sum_congr rfl
  intro a _
  rw [show (a:ℝ)/d*i=(a:ℝ)/d*↑(i-r:ℕ)+(a:ℝ)/d*r by
    rw [Nat.cast_sub hr];ring,e_add,mul_assoc,e_unit,mul_one]

def sectionSet (t u d r : ℕ) := (Triple.segment t u).filter fun i => i ≡ r [MOD d]

lemma section_identity {t u d r : ℕ} (hd : 0 < d) (hr : r ≤ u) (w : ℕ → ℂ) (α : ℝ) :
    (d:ℂ)*expSum w (sectionSet t u d r) α =
      ∑ a∈Icc 1 d, expSum w (Triple.segment t u) (α+(a:ℝ)/d) *
        conj (e ((a:ℝ)/d*r)) := by
  unfold expSum sectionSet
  simp only [sum_filter,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he := frequency_select hd (hr.trans (mem_Ioc.mp hi).1.le)
  have hh := congrArg (fun a => w i*e (α*i)*a) he
  rw [mul_sum] at hh
  simp_rw [add_mul,e_add]
  simp only [mul_assoc] at hh ⊢
  rw [hh]
  by_cases h : i ≡ r [MOD d] <;> simp [h]
  ring

lemma section_close {t u d r : ℕ} (hd : 0 < d) (hr : r ≤ u)
    {w v : ℕ → ℂ} {L : ℝ} (h : close (Triple.segment t u) w v L) :
    close (sectionSet t u d r) w v L := by
  intro α
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < d)
  rw [← Complex.norm_natCast d,← norm_mul,mul_sub,section_identity hd hr,section_identity hd hr,
    ← sum_sub_distrib,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  rw [show (d:ℝ)*L = ∑ _∈Icc 1 d,L by simp [nsmul_eq_mul]]
  apply sum_le_sum
  intro a _
  rw [← sub_mul,norm_mul,RCLike.norm_conj,norm_e,mul_one]
  exact h _

end
end Barycenter.LocalFourth

-- LocalTotal
namespace Barycenter.LocalFourth
open Finset Real Filter Triple Sifting Weigh
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped ComplexConjugate

def part (t u z d r m y : ℕ) : ℝ :=
  ‖count3 (sectionSet t u d r) (whole t) (rwgt z.primesLE) (rwgt z.primesLE) (rwgt z.primesLE) m y -
     count3 (sectionSet t u d r) (whole t) (pwgt z) (pwgt z) (pwgt z) m y‖

lemma part_energy {t u A z d r : ℕ} (h : ready t A z) (hu : t ≤ u) (hv : u ≤ 12*t) (hd : 0 < d) (hr' : r ≤ u) :
    ∑ m∈Icc 1 (100*t), ∑ y∈Icc 1 (100*t), part t u z d r m y ^ 2 ≤
       9*(2*scaleD t A)^2*((100*t:ℕ):ℝ)^2*(4*log t)^4 := by
  have ht := h.1
  have hl := h.2.1
  have hs : sectionSet t u d r ⊆ whole t := by
    intro i hi
    have := mem_Ioc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hw : whole t ⊆ Icc 1 (100*t) := Icc_subset_Icc le_rfl (by omega)
  have hc (i : ℕ) (hi : i∈sectionSet t u d r) (j : ℕ) (hj : j∈whole t) :
      i+j ∈ Icc 1 (100*t) := by
    have := mem_Icc.mp (hs hi)
    have := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hr : small (whole t) (rwgt z.primesLE) (4*log t) := by
    intro i _
    unfold rwgt
    split <;> simp only [norm_one,norm_zero] <;> linarith
  refine compare_energy (by omega) (hs.trans hw) hw hc hr (psmall ht z)
    (fun _ hi => psmall ht z _ (hs hi)) (section_close hd hr' (segment_close h hu hv)) ?_
  intro α
  have hx := h.2.2.2.2 (32*t) (by omega) le_rfl α
  exact hx.trans (by linarith [(norm_nonneg _).trans hx])


def unitPrice (t A : ℕ) := 96*scaleD t A*((100*t:ℕ):ℝ)^2 * (log t)^2

lemma part_total {t u A z d r : ℕ} (h : ready t A z) (hu : t ≤ u) (hv : u ≤ 12*t)
    (hd : 0 < d) (hr : r ≤ u) (M : Finset (ℕ × ℕ)) (hm : M ⊆ grid t) :
    ∑ x∈M,part t u z d r x.1 x.2 ≤ unitPrice t A := by
  have hp := h.2.1
  have he := part_energy h hu hv hd hr
  let F := fun x : ℕ × ℕ => part t u z d r x.1 x.2
  have h₁ := sum_mul_sq_le_sq_mul_sq (grid t) (fun _ => (1:ℝ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h₁
  have h₂ : ∑ x∈grid t,F x^2 ≤ 9*(2*scaleD t A)^2*((100*t:ℕ):ℝ)^2*(4*log t)^4 := by
    rw [grid,sum_product]
    exact he
  refine (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => norm_nonneg _)).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by unfold unitPrice scaleD; positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans_eq ?_)
  rw [grid,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,unitPrice]
  ring

def sectionBudget (t u z D m y : ℕ) :=
  ∑ d∈Icc 1 D, ∑ r∈range D,part t u z d r m y

lemma total_budget {t u A z D : ℕ} (h : ready t A z) (hu : t ≤ u) (hv : u ≤ 12*t)
    (hd : D ≤ t) (M : Finset (ℕ × ℕ)) (hm : M ⊆ grid t) :
    ∑ x∈M,sectionBudget t u z D x.1 x.2 ≤ (D:ℝ)^2*unitPrice t A := by
  unfold sectionBudget
  simp_rw [sum_comm (s:=M) (t:=Icc 1 D),sum_comm (s:=M) (t:=range D)]
  have he (d : ℕ) (h₁ : d∈Icc 1 D) (r : ℕ) (h₂ : r∈range D) :=
    part_total h hu hv (mem_Icc.mp h₁).1 (le_trans (mem_range.mp h₂).le (hd.trans hu)) M hm
  refine (sum_le_sum fun d h₁ => sum_le_sum (he d h₁)).trans_eq ?_
  rw [sum_const,sum_const,Nat.card_Icc,Nat.add_sub_cancel,card_range,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

end
end Barycenter.LocalFourth

-- LocalTrue
namespace Barycenter.LocalFourth
open Finset Real Filter Triple Sifting Weigh
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped ComplexConjugate


def trueW (z m y i : ℕ) := ‖pwgt z i‖ * ‖pwgt z (m-i)‖ * ‖pwgt z (y-i)‖
def trueMass (u t m y z : ℕ) := measured (Triple.segment t u) (trueW z m y)
  (by intro i _; unfold trueW; positivity) (fun i => m+i) y ∅

lemma cast_norm_pwgt (z n : ℕ) : (‖pwgt z n‖:ℂ) = pwgt z n := by
  unfold pwgt
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_unit z).1,
    Complex.ofReal_mul]
  unfold primeOnly
  split
  next h =>
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt h.pos) : (1:ℝ) ≤ n))]
  simp

lemma trueW_cast (z m y i : ℕ) : (trueW z m y i:ℂ) = pwgt z i * pwgt z (m-i) * pwgt z (y-i) := by
  simp only [trueW,Complex.ofReal_mul,cast_norm_pwgt]

variable {u t z m y i : ℕ} {U : SetN}

lemma admissible_iff (hm : i ≤ m) (hy : i ≤ y) :
    admissible m y z i ↔ avoid z.primesLE i ∧ avoid z.primesLE (m-i) ∧ avoid z.primesLE (y-i) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro p hp hd
      exact h p hp (by simp [banned,Nat.mod_eq_zero_of_dvd hd])
    · intro p hp hd
      have hh : i%p=m%p := (Nat.modEq_iff_dvd' hm).mpr hd
      exact h p hp (by simp [banned,hh])
    intro p hp hd
    have hh : i%p=y%p := (Nat.modEq_iff_dvd' hy).mpr hd
    exact h p hp (by simp [banned,hh])
  intro h p hp hd
  simp only [banned,mem_insert,mem_singleton] at hd
  rcases hd with hd|hd|hd
  · exact h.1 p hp (Nat.dvd_of_mod_eq_zero hd)
  · exact h.2.1 p hp ((Nat.modEq_iff_dvd' hm).mp hd)
  exact h.2.2 p hp ((Nat.modEq_iff_dvd' hy).mp hd)

lemma model_cast (hm : i ≤ m) (hy : i ≤ y) :
    (modelWeight m y z i:ℂ) = rwgt z.primesLE i * rwgt z.primesLE (m-i) * rwgt z.primesLE (y-i) := by
  unfold modelWeight Barycenter.Cube.test rwgt
  by_cases h₁ : avoid z.primesLE i <;> by_cases h₂ : avoid z.primesLE (m-i) <;>
    by_cases h₃ : avoid z.primesLE (y-i) <;> simp [admissible_iff hm hy,h₁,h₂,h₃]

lemma section_count (h : box t u m y) (d r : ℕ) (w : ℕ → ℂ) :
    count3 (sectionSet t u d r) (whole t) w w w m y =
      ∑ q∈sectionSet t u d r,w q*w (m-q)*w (y-q) := by
  apply sum_congr rfl
  intro q hq
  obtain ⟨_,h₁,h₂,_,h₃,h₄,_⟩ := inside h (mem_filter.mp hq).1
  rw [sum_eq_single_of_mem (m-q) h₃, sum_eq_single_of_mem (y-q) h₄,
    ite_eq_left (show m=q+(m-q) by omega),ite_eq_left (show y=q+(y-q) by omega)]
  · intro r _ hne
    simp [show y≠q+r by omega]
  intro j _ hne
  simp [show m≠q+j by omega]

lemma measured_eq {w : ℕ → ℝ} {f : ℕ → ℂ} {hw : ∀ i∈Triple.segment t u, 0 ≤ w i}
    (h : box t u m y) (hu : pure U)
    (he : ∀ i∈Triple.segment t u,(w i:ℂ)=f i*f (m-i)*f (y-i)) :
    ((measured (Triple.segment t u) w hw (fun i => m+i) y ∅).val ∅ U:ℂ) =
      count3 (sectionSet t u (modP U) (extra m y (modP U))) (whole t) f f f m y := by
  rw [section_count h]
  simp only [measured,empty_union,Complex.ofReal_sum,sectionSet,sum_filter]
  apply sum_congr rfl
  intro i hi
  have hd := mod_pos hu
  have hf : i ≡ extra m y (modP U) [MOD modP U] ↔ validHit y (m+i) ∅ U := by
    rw [force_iff hu,← extra_iff hd]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (show extra m y (modP U) < modP U from Nat.mod_lt _ hd)]
  by_cases h₀ : validHit y (m+i) ∅ U
  · rw [ite_eq_left (hf.mpr h₀),Barycenter.Cube.test,ite_eq_left h₀,mul_one,he i hi]
  rw [ite_eq_right (fun hh => h₀ (hf.mp hh)),Barycenter.Cube.test,ite_eq_right h₀,mul_zero,
    Complex.ofReal_zero]

end
end Barycenter.LocalFourth

-- LocalBound
namespace Barycenter.LocalFourth
open Finset Real Filter Triple Sifting Weigh
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
variable {u t m y z D : ℕ} {P U : SetN}

lemma exact_section (h : box t u m y) (hu : pure U) :
    Weigh.err (trueMass u t m y z) (cell u t m y z) ∅ U =
      part t u z (modP U) (extra m y (modP U)) m y := by
  have he : ((cell u t m y z).val ∅ U:ℂ) =
      count3 (sectionSet t u (modP U) (extra m y (modP U))) (whole t)
        (rwgt z.primesLE) (rwgt z.primesLE) (rwgt z.primesLE) m y := by
    unfold cell
    refine measured_eq h hu ?_
    intro i hi
    have hx := inside h hi
    exact model_cast hx.2.1.le hx.2.2.1.le
  have hf : ((trueMass u t m y z).val ∅ U:ℂ) =
      count3 (sectionSet t u (modP U) (extra m y (modP U))) (whole t)
        (pwgt z) (pwgt z) (pwgt z) m y := by
    unfold trueMass
    exact measured_eq h hu (fun i _ => trueW_cast z m y i)
  rw [part,← he,← hf,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  rfl

lemma budget_bound (h : box t u m y) (hp : pure P) :
    remain (trueMass u t m y z) (cell u t m y z) D P ∅ ≤ sectionBudget t u z D m y := by
  have he (U : SetN) (hu : U∈trials D P) : pure U :=
    fun p hh => hp p (mem_powerset.mp (mem_filter.mp hu).1 hh)
  have hs : (trials D P).image modP ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨mod_pos (he U hu),(mem_filter.mp hu).2⟩
  have hi : Set.InjOn modP (trials D P) := by
    intro U hu V hv eq
    exact (factors (he U hu)).symm.trans ((congrArg Nat.primeFactors eq).trans (factors (he V hv)))
  rw [remain_empty,sectionBudget]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _))
  rw [sum_image hi]
  apply sum_le_sum
  intro U hu
  rw [exact_section h (he U hu)]
  have hn : extra m y (modP U) < D :=
    (Nat.mod_lt _ (mod_pos (he U hu))).trans_le (mem_filter.mp hu).2
  exact single_le_sum (f:=fun r => part t u z (modP U) r m y)
    (fun _ _ => norm_nonneg _) (mem_range.mpr hn)

theorem true_lower (h : box t u m y) (hc : Clean m y) (hz : 16 ≤ z)
    (hs : D*z^89 ≤ t) (hp : P ⊆ z.primesLE) {w : ℕ} (hw : 2 ≤ w)
    (hp' : P ⊆ w.primesLE) (hd : w^130 ≤ D) :
    (t:ℝ)/(9600*(log z)^4) ≤ (trueMass u t m y z).val P ∅ + sectionBudget t u z D m y := by
  have hh := h
  unfold Triple.box at hh
  have hu : t ≤ u := by omega
  have hu' : u ≤ 12*t := by omega
  have h₀ : pure P := fun i hi => (Nat.mem_primesLE.mp (hp hi)).2
  have hd' : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hs' : z^88 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 88 ≤ 89)).trans
    ((Nat.le_mul_of_pos_left _ hd').trans hs)
  have he := lower (trueMass u t m y z) _ (cell_good hc (by omega) hu hu' hs hp)
    w hw h₀ (fun i hi => (Nat.mem_primesLE.mp (hp' hi)).1) hd
  refine le_trans ?_ (he.trans (add_le_add_right (budget_bound h h₀) _))
  rw [show (t:ℝ)/(9600*(log z)^4) = 3/4*((t:ℝ)/(7200*(log z)^4)) by ring]
  exact mul_le_mul_of_nonneg_left (cell_lower hc hz hu hu' hs' hp) (by norm_num)

end
end Barycenter.LocalFourth
#print axioms Barycenter.LocalFourth.holes_ok
#print axioms Barycenter.LocalFourth.interval_estimate
#print axioms Barycenter.LocalFourth.cell_progression
#print axioms Barycenter.LocalFourth.cell_good
#print axioms Barycenter.LocalFourth.cell_lower
#print axioms Barycenter.LocalFourth.section_close
#print axioms Barycenter.LocalFourth.total_budget
#print axioms Barycenter.LocalFourth.measured_eq
#print axioms Barycenter.LocalFourth.true_lower
