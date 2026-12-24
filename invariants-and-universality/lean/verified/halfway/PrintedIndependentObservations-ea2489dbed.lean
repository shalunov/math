
module
public import SharpRepairFrontierMaps
public import PrintedOddsAdditiveSubgroups
import all PrintedOddsAdditiveSubgroups
import all SharpRepairFrontierMaps
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget

noncomputable def graphBudgetFloor (n : ℕ) (v : ℝ) : ℕ := ⌊(n:ℝ)*v⌋₊
noncomputable def graphBudgetFraction (n : ℕ) (v : ℝ) : ℝ := (n:ℝ)*v-graphBudgetFloor n v

lemma graphBudgetFraction_bounds {n : ℕ} {v : ℝ} (hv : 0≤v) :
    0 ≤ graphBudgetFraction n v ∧ graphBudgetFraction n v < 1 := by
  have hnv : 0≤(n:ℝ)*v := by positivity
  unfold graphBudgetFraction graphBudgetFloor
  exact ⟨sub_nonneg.mpr (Nat.floor_le hnv),by linarith [Nat.lt_floor_add_one ((n:ℝ)*v)]⟩

/-- The exact integer chord at the two bracketing integer counts. -/
theorem graphBudget_chord {n : ℕ} (hn : 0<n) {v : ℝ} (hv : 0≤v) (k : ℕ) :
    min v ((k:ℝ)/n) ≤
      (graphBudgetFloor n v+(graphBudgetFraction n v)*((k:ℝ)-graphBudgetFloor n v))/n := by
  let b := graphBudgetFloor n v
  let r := graphBudgetFraction n v
  have hr := graphBudgetFraction_bounds (n:=n) hv
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hbr : (b:ℝ)+r=(n:ℝ)*v := by dsimp [r,graphBudgetFraction,b];ring
  by_cases h : k≤b
  · have hkr : (k:ℝ)≤b := by exact_mod_cast h
    refine (min_le_right _ _).trans ((div_le_div_iff_of_pos_right hn').mpr ?_)
    change (k:ℝ)≤(b:ℝ)+r*((k:ℝ)-b)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2.le) (sub_nonneg.mpr hkr)]
  · have hkb : (b:ℝ)+1≤k := by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
    refine (min_le_left _ _).trans ((le_div_iff₀ hn').mpr ?_)
    change v*(n:ℝ)≤(b:ℝ)+r*((k:ℝ)-b)
    calc
      _=(b:ℝ)+r := by rw [hbr,mul_comm]
      _≤_ := by nlinarith [mul_nonneg hr.1 (show 0≤(k:ℝ)-b-1 by linarith)]

theorem graphBudget_chord_eq {n : ℕ} (hn : 0<n) {v : ℝ} (hv : 0≤v)
    (k : ℕ) (hk : k=graphBudgetFloor n v ∨ k=graphBudgetFloor n v+1) :
    min v ((k:ℝ)/n) =
      (graphBudgetFloor n v+(graphBudgetFraction n v)*((k:ℝ)-graphBudgetFloor n v))/n := by
  let b := graphBudgetFloor n v
  let r := graphBudgetFraction n v
  have hr := graphBudgetFraction_bounds (n:=n) hv
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hbr : (b:ℝ)+r=(n:ℝ)*v := by dsimp [r,graphBudgetFraction,b];ring
  rcases hk with rfl|rfl
  · rw [min_eq_right ((div_le_iff₀ hn').2 (by linarith [hr.1]))]
    ring
  · rw [Nat.cast_add,Nat.cast_one,min_eq_left ((le_div_iff₀ hn').2 (by linarith [hr.2]))]
    have he : v=((b:ℝ)+r)/n := (eq_div_iff hn'.ne').2 (by linarith)
    change v=((b:ℝ)+r*((b:ℝ)+1-b))/n
    exact he.trans (by ring)

#print axioms graphBudget_chord
#print axioms graphBudget_chord_eq
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget

noncomputable def stratifiedPoint {n : ℕ} (u : ℝ) (j : Fin n) : ℝ :=
  (((j : ℕ) : ℝ)+u)/n

noncomputable def stratifiedIntervalCount (n : ℕ) (u l r : ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun j=>stratifiedPoint u j∈Ioc l r)).card

theorem stratifiedIntervalCount_eq (n : ℕ) (hn : 0<n) {u l r : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) (hl : 0≤l) (hr : r≤1) :
    stratifiedIntervalCount n u l r =
      (⌊(n:ℝ)*r-u⌋-⌊(n:ℝ)*l-u⌋ : ℤ).toNat := by
  classical
  let F := (Finset.univ : Finset (Fin n)).filter (fun j=>stratifiedPoint u j∈Ioc l r)
  let e : Fin n↪ℤ := ⟨fun j=>(j.val:ℤ),fun i j h=>Fin.ext (Int.ofNat_inj.mp h)⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hFin (j : Fin n) :
      j∈F ↔ e j∈Finset.Ioc ⌊(n:ℝ)*l-u⌋ ⌊(n:ℝ)*r-u⌋ := by
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioc,mem_Ioc]
    change l<((j.val:ℝ)+u)/n ∧ ((j.val:ℝ)+u)/n≤r ↔
      ⌊(n:ℝ)*l-u⌋<(j.val:ℤ) ∧ (j.val:ℤ)≤⌊(n:ℝ)*r-u⌋
    rw [lt_div_iff₀ hn',div_le_iff₀ hn',Int.floor_lt,Int.le_floor]
    push_cast
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
  have hm : F.map e = Finset.Ioc ⌊(n:ℝ)*l-u⌋ ⌊(n:ℝ)*r-u⌋ := by
    ext z
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact (hFin j).mp hj
    · intro hz
      have hzl := Int.floor_lt.mp (Finset.mem_Ioc.mp hz).1
      have hzr := Int.le_floor.mp (Finset.mem_Ioc.mp hz).2
      have h0 : -1<(z:ℝ) := by nlinarith [mul_nonneg hn'.le hl,hu.2]
      have h0i : (-1:ℤ)<z := by exact_mod_cast h0
      have hz0 : 0≤z := by omega
      have hzN : (z:ℝ)<n := by nlinarith [mul_le_mul_of_nonneg_left hr hn'.le,hu.1]
      have hzn : z<(n:ℤ) := by exact_mod_cast hzN
      let j : Fin n := ⟨z.toNat,by
        have hh := Int.toNat_of_nonneg hz0
        omega⟩
      have hej : e j=z := Int.toNat_of_nonneg hz0
      exact Finset.mem_map.mpr ⟨j,(hFin j).mpr (hej.symm ▸ hz),hej⟩
  calc
    _=F.card := rfl
    _=(F.map e).card := (Finset.card_map e).symm
    _=_ := by rw [hm,Int.card_Ioc]

theorem stratifiedIntervalCount_bracket (n : ℕ) (hn : 0<n) {u l r : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) (hl : 0≤l) (hlr : l≤r) (hr : r≤1) :
    stratifiedIntervalCount n u l r=graphBudgetFloor n (r-l) ∨
      stratifiedIntervalCount n u l r=graphBudgetFloor n (r-l)+1 := by
  let a := (n:ℝ)*l-u
  let b := (n:ℝ)*(r-l)
  have hAb : a+b=(n:ℝ)*r-u := by dsimp [a,b];ring
  have hB : 0≤b := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hlr)
  have hFl : 0≤⌊b⌋ := Int.floor_nonneg.mpr hB
  rw [stratifiedIntervalCount_eq n hn hu hl hr,←hAb]
  change (⌊a+b⌋-⌊a⌋).toNat=⌊b⌋₊ ∨ (⌊a+b⌋-⌊a⌋).toNat=⌊b⌋₊+1
  rw [←Int.floor_toNat]
  rcases (show ⌊a+b⌋-⌊a⌋=⌊b⌋ ∨ ⌊a+b⌋-⌊a⌋=⌊b⌋+1 from by
    have h₀ := Int.le_floor_add a b
    have h₁ := Int.le_floor_add_floor a b
    omega) with h|h
  · exact Or.inl (congrArg Int.toNat h)
  · right
    rw [h]
    omega

#print axioms stratifiedIntervalCount_bracket
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget
open InvariantsUniversality.Transport.ConditionalRead

noncomputable def clampI (x : ℝ) : ℝ := min 1 (max 0 x)

lemma clampI_nonneg (x : ℝ) : 0≤clampI x :=
  le_min zero_le_one (le_max_left _ _)

lemma clampI_eq_pospart_diff (x : ℝ) :
    clampI x=max 0 x-max 0 (x-1) := by
  unfold clampI
  by_cases h₀ : x≤0
  · rw [max_eq_left h₀,max_eq_left (by linarith),min_eq_right zero_le_one,sub_zero]
  · rw [max_eq_right (le_of_not_ge h₀)]
    by_cases h₁ : x≤1
    · rw [max_eq_left (sub_nonpos.mpr h₁),min_eq_right h₁,sub_zero]
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h₁)),min_eq_left (le_of_not_ge h₁)]
      ring

lemma sum_clampI_strata (n : ℕ) (x : ℝ) :
    (∑ i : Fin n, clampI ((n:ℝ)*x-i.val)) = (n:ℝ)*clampI x := by
  have hs : (∑ i : Fin n, clampI ((n:ℝ)*x-i.val)) =
      ∑ i ∈ Finset.range n, clampI ((n:ℝ)*x-i) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ=>clampI ((n:ℝ)*x-i)) n
  rw [hs]
  have hTel (k : ℕ) :
      (∑ i ∈ Finset.range k,clampI ((n:ℝ)*x-i))=max 0 ((n:ℝ)*x)-max 0 ((n:ℝ)*x-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,clampI_eq_pospart_diff,Nat.cast_succ,
        show (n:ℝ)*x-k-1=(n:ℝ)*x-(k+1) by ring]
      ring
  have hs' (t : ℝ) : max 0 ((n:ℝ)*t)=(n:ℝ)*max 0 t := by
    simpa only [mul_zero] using (mul_max_of_nonneg 0 t (Nat.cast_nonneg n : (0:ℝ)≤n)).symm
  rw [hTel,clampI_eq_pospart_diff,mul_sub,hs',show (n:ℝ)*x-n=(n:ℝ)*(x-1) by ring,hs']

theorem uniformReal_Iic_clamp (v : ℝ) :
    uniformReal (Iic v) = ENNReal.ofReal (clampI v) := by
  by_cases hv0 : v≤0
  · rw [show clampI v=0 by simp [clampI,max_eq_left hv0],ENNReal.ofReal_zero]
    exact measure_mono_null (show Iic v⊆(Ioo (0:ℝ) 1)ᶜ from fun x hx h =>
      (not_lt_of_ge (hx.trans hv0)) h.1)
      (ae_iff.mp ae_uniformReal_between)
  · by_cases hv1 : v≤1
    · rw [show clampI v=v by simp [clampI,max_eq_right (le_of_not_ge hv0),min_eq_right hv1]]
      exact uniformReal_Iic v (le_of_not_ge hv0) hv1
    · rw [show clampI v=1 by simp [clampI,max_eq_right (le_of_not_ge hv0),min_eq_left (le_of_not_ge hv1)],
        ENNReal.ofReal_one]
      exact (mem_ae_iff_prob_eq_one measurableSet_Iic).mp
        (ae_uniformReal_between.mono (fun x h=>h.2.le.trans (le_of_not_ge hv1)))

noncomputable def graphicUniformIndex (n : ℕ) : Measure (Fin n) :=
  (n:ℝ≥0∞)⁻¹ • Measure.count

theorem graphicUniformIndex_singleton {n : ℕ} (i : Fin n) :
    graphicUniformIndex n {i}=(n:ℝ≥0∞)⁻¹ := by
  simp [graphicUniformIndex,Measure.smul_apply,smul_eq_mul]

instance graphicUniformIndex_probability (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (graphicUniformIndex n) :=
  ⟨by
    rw [graphicUniformIndex,Measure.smul_apply,smul_eq_mul,Measure.count_univ]
    simp only [ENat.card_eq_coe_fintype_card,Fintype.card_fin,ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (NeZero.ne n)) (ENNReal.natCast_ne_top _)⟩

theorem stratifiedPoint_measurable (n : ℕ) :
    Measurable (fun x : Fin n×ℝ=>stratifiedPoint x.2 x.1) := by
  have h : Measurable (fun i : Fin n=> (i.val:ℝ)) := measurable_of_countable _
  exact ((h.comp measurable_fst).add measurable_snd).div_const _

theorem stratifiedPoint_uniform (n : ℕ) [NeZero n] :
    ((graphicUniformIndex n).prod uniformReal).map (fun x : Fin n×ℝ=>stratifiedPoint x.2 x.1)=uniformReal := by
  apply Measure.ext_of_Iic
  intro x
  have hm := stratifiedPoint_measurable n
  rw [Measure.map_apply hm measurableSet_Iic,Measure.prod_apply (hm measurableSet_Iic)]
  have hn : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hx (i : Fin n) :
      Prod.mk i ⁻¹' ((fun x : Fin n×ℝ=>stratifiedPoint x.2 x.1) ⁻¹' Iic x) = Iic ((n:ℝ)*x-i.val) := by
    ext u
    change ((i.val:ℝ)+u)/n≤x ↔ u≤(n:ℝ)*x-i.val
    rw [div_le_iff₀ hn]
    constructor <;> intro H <;> linarith
  simp_rw [hx,uniformReal_Iic_clamp]
  rw [graphicUniformIndex,lintegral_smul_measure,lintegral_count,tsum_fintype,smul_eq_mul,
    ←ENNReal.ofReal_sum_of_nonneg (fun i _=>clampI_nonneg _),sum_clampI_strata,
    ENNReal.ofReal_mul hn.le,ENNReal.ofReal_natCast,←mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast (NeZero.ne n)) (ENNReal.natCast_ne_top _),one_mul]

#print axioms stratifiedPoint_uniform
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget
open InvariantsUniversality.Transport.ConditionalRead
set_option linter.style.haveILetI false

theorem uniformReal_Ioc_real {l r : ℝ} (hl : 0≤l) (hlr : l≤r) (hr : r≤1) :
    uniformReal.real (Ioc l r)=r-l := by
  have he : Ioc l r ∪ Iic l=Iic r := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Iic]
    constructor
    · intro h
      exact h.elim And.right (fun h=>h.trans hlr)
    · intro h
      by_cases h' : x≤l
      · exact Or.inr h'
      · exact Or.inl ⟨lt_of_not_ge h',h⟩
  have hd : Disjoint (Ioc l r) (Iic l) :=
    disjoint_left.mpr fun _ h h'=>h.1.not_ge h'
  have h := measureReal_union (μ:=uniformReal) hd (measurableSet_Iic (a:=l))
  have hR : uniformReal.real (Iic r)=r := by
    rw [measureReal_def,uniformReal_Iic r (hl.trans hlr) hr,ENNReal.toReal_ofReal (hl.trans hlr)]
  have hL : uniformReal.real (Iic l)=l := by
    rw [measureReal_def,uniformReal_Iic l hl (hlr.trans hr),ENNReal.toReal_ofReal hl]
  rw [he,hR,hL] at h
  linarith

/-- Every target level has a physical quantile interval, including singleton
levels of mass zero. Endpoints are disregarded only for the uniform law. -/
theorem exists_uniform_interval_sampler {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ Q : ℝ→Y, Measurable Q ∧ uniformReal.map Q=ν ∧
      ∀ y,∃ l r : ℝ, 0≤l ∧ l≤r ∧ r≤1 ∧ r-l=ν.real {y} ∧
        Q ⁻¹' {y} =ᵐ[uniformReal] Ioc l r := by
  haveI : Nonempty Y := by
    by_contra! H
    have he : (univ : Set Y)=∅ := by ext y; exact (H.false y).elim
    exact zero_ne_one ((measure_empty (μ:=ν)).symm.trans (he ▸ measure_univ))
  let e := embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  let ν' := ν.map e
  haveI : IsProbabilityMeasure ν' :=
    ⟨by rw [show ν'=ν.map e from rfl,Measure.map_apply he.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let ρ := (Measure.dirac ()).prod ν'
  have hρ : ρ.fst=Measure.dirac () := by
    change ((Measure.dirac ()).prod ν').map Prod.fst=_
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  let q : ℝ→ℝ := fun u=>quantile (cdf ρ) ((),u)
  have mq : Measurable q := (measurable_cdf_quantile ρ).comp measurable_prodMk_left
  have hq : uniformReal.map q=ν' := by
    rw [show uniformReal.map q=conditionalReal ρ () from uniformReal_map_quantile ρ ()]
    apply Measure.ext
    intro s hs
    have H := conditionalReal_rect ρ (s:=univ) MeasurableSet.univ hs
    have hm : Measurable (fun x : Unit=>(conditionalReal ρ x) s) :=
      (Measure.measurable_coe hs).comp (measurable_conditionalReal ρ)
    rw [hρ,setLIntegral_univ,lintegral_dirac' _ hm,show ρ=(Measure.dirac ()).prod ν' from rfl,
      Measure.prod_prod,measure_univ,one_mul] at H
    exact H
  let Q := he.invFun ∘ q
  have mQ : Measurable Q := he.measurable_invFun.comp mq
  have hQ : uniformReal.map Q=ν := by
    rw [show Q=he.invFun ∘ q from rfl,←Measure.map_map he.measurable_invFun mq,hq,
      show ν'=ν.map e from rfl,Measure.map_map he.measurable_invFun he.measurable,
      show he.invFun ∘ e=id from funext he.leftInverse_invFun,Measure.map_id]
  have hqRange : ∀ᵐ u ∂uniformReal,q u∈range e := by
    rw [ae_iff]
    change uniformReal (q ⁻¹' (range e)ᶜ)=0
    rw [←Measure.map_apply mq he.measurableSet_range.compl,hq,show ν'=ν.map e from rfl,
      Measure.map_apply he.measurable he.measurableSet_range.compl]
    have h : e ⁻¹' (range e)ᶜ=∅ := by ext y; simp
    rw [h,measure_empty]
  have hRange (v : ℝ) : cdf ρ () v∈Icc (0:ℝ) 1 :=
    ⟨stieltjesOfMeasurableRat_nonneg _ _ _,stieltjesOfMeasurableRat_le_one _ _ _⟩
  refine ⟨Q,mQ,hQ,fun y=>?_⟩
  let t := e y
  let H : Set ℝ := (cdf ρ ()) '' Iio t
  let l := sSup H
  let r := cdf ρ () t
  have hH : H.Nonempty := ⟨cdf ρ () (t-1),⟨t-1,by simp,rfl⟩⟩
  have hHr : ∀ v∈H,v≤r := by
    rintro _ ⟨x,hx,rfl⟩
    exact (cdf ρ ()).mono hx.le
  have hHb : BddAbove H := ⟨r,hHr⟩
  have hl : 0≤l := (hRange (t-1)).1.trans (le_csSup hHb ⟨t-1,by simp,rfl⟩)
  have hlr : l≤r := csSup_le hH hHr
  have hr : r≤1 := (hRange t).2
  have heq : Q ⁻¹' {y} =ᵐ[uniformReal] Ioc l r := by
    have hNull : ∀ᵐ u ∂uniformReal,u≠l := by
      rw [ae_iff,show {a : ℝ | ¬a≠l}={l} by ext a; simp]
      exact (Measure.absolutelyContinuous_of_le
        (show uniformReal≤volume from Measure.restrict_le_self)) (measure_singleton (μ:=volume) l)
    filter_upwards [ae_uniformReal_between,hqRange,hNull] with u hu hd hu'
    have hRead (v : ℝ) : q u≤v ↔ u≤cdf ρ () v :=
      quantile_le_iff _ () hu (cdf_top ρ ()) (cdf_bot ρ ()) v
    have hreadY : Q u=y ↔ q u=t := by
      obtain ⟨z,hz⟩ := hd
      change he.invFun (q u)=y ↔ q u=e y
      rw [←hz,he.leftInverse_invFun]
      exact he.injective.eq_iff.symm
    apply propext
    change Q u=y ↔ l<u ∧ u≤r
    rw [hreadY]
    constructor
    · intro h
      have hlu : l≤u := csSup_le hH (by
        rintro _ ⟨v,hv,rfl⟩
        have hn : ¬q u≤v := by rw [h];exact not_le_of_gt hv
        exact le_of_not_ge (fun hh=>hn ((hRead v).mpr hh)))
      exact ⟨lt_of_le_of_ne hlu hu'.symm,(hRead t).mp h.le⟩
    · rintro ⟨huL,huR⟩
      refine le_antisymm ((hRead t).mpr huR) (le_of_not_gt ?_)
      intro hlt
      have hq' := (hRead (q u)).mp le_rfl
      exact huL.not_ge (hq'.trans (le_csSup hHb ⟨q u,hlt,rfl⟩))
  refine ⟨l,r,hl,hlr,hr,?_,heq⟩
  have hh := congrArg (fun ρ : Measure Y=>ρ {y}) hQ
  rw [Measure.map_apply mQ (measurableSet_singleton _),measure_congr heq] at hh
  have hh' := congrArg ENNReal.toReal hh
  exact (uniformReal_Ioc_real hl hlr hr).symm.trans hh'

#print axioms exists_uniform_interval_sampler
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget
open InvariantsUniversality.Transport.ConditionalRead
set_option linter.style.haveILetI false

noncomputable def graphBudgetCount {X Y : Type*} {n : ℕ} (T : Fin n→X→Y) (x : X) (y : Y) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun j=>T j x=y)).card

theorem graphBudgetCount_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ} (T : Fin n→X→Y)
    (mT : ∀ j,Measurable (T j)) (y : Y) :
    Measurable (fun x=>graphBudgetCount T x y) := by
  classical
  have H (j : Fin n) : Measurable (fun x=>if T j x=y then (1:ℕ) else 0) :=
    measurable_const.ite ((mT j) (measurableSet_singleton y)) measurable_const
  have h := Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun j _=>H j)
  simpa only [graphBudgetCount,Finset.sum_boole,Nat.cast_id] using h

theorem graphBudgetCount_le {X Y : Type*} {n : ℕ} (T : Fin n→X→Y) (x : X) (y : Y) :
    graphBudgetCount T x y≤n := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

lemma graphicUniformIndex_map_add (n : ℕ) [NeZero n] (j : Fin n) :
    (graphicUniformIndex n).map (fun r=>r+j)=graphicUniformIndex n := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
  have H : (fun r : Fin n=>r+j) ⁻¹' {b}={b-j} := by
    ext r
    simp only [mem_preimage,mem_singleton_iff,eq_sub_iff_add_eq]
  rw [H,graphicUniformIndex_singleton,graphicUniformIndex_singleton]

noncomputable def graphicRotatedPoint {n : ℕ} [NeZero n] (j : Fin n) (x : Fin n×ℝ) : ℝ :=
  stratifiedPoint x.2 (x.1+j)

set_option maxHeartbeats 1000000 in
theorem graphicRotatedPoint_preserving (n : ℕ) [NeZero n] (j : Fin n) :
    MeasurePreserving (graphicRotatedPoint j) ((graphicUniformIndex n).prod uniformReal) uniformReal := by
  have hg : Measurable (fun x : Fin n×ℝ=>stratifiedPoint x.2 x.1) := stratifiedPoint_measurable n
  have hrot : Measurable (fun r : Fin n=>r+j) := measurable_of_countable _
  have hgm : Measurable (Prod.map (fun r : Fin n=>r+j) (id : ℝ→ℝ)) :=
    (hrot.comp measurable_fst).prodMk measurable_snd
  refine ⟨hg.comp hgm,?_⟩
  rw [show graphicRotatedPoint j = (fun x : Fin n×ℝ=>stratifiedPoint x.2 x.1) ∘
    Prod.map (fun r : Fin n=>r+j) (id : ℝ→ℝ) from rfl,
    ←Measure.map_map hg hgm,←Measure.map_prod_map _ _ hrot measurable_id,
    graphicUniformIndex_map_add,Measure.map_id,stratifiedPoint_uniform]

theorem count_shifted_strata {n : ℕ} [NeZero n] (r : Fin n) (u l v : ℝ) :
    ((Finset.univ : Finset (Fin n)).filter (fun j=>stratifiedPoint u (r+j)∈Ioc l v)).card =
      stratifiedIntervalCount n u l v := by
  classical
  let e : Fin n↪Fin n := ⟨fun j=>r+j,fun _ _ h=>add_left_cancel h⟩
  let F := (Finset.univ : Finset (Fin n)).filter (fun j=>stratifiedPoint u (r+j)∈Ioc l v)
  have h : F.map e=(Finset.univ : Finset (Fin n)).filter (fun j=>stratifiedPoint u j∈Ioc l v) := by
    ext j
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      change stratifiedPoint u (r+i)∈Ioc l v
      simpa only [F,Finset.mem_filter,Finset.mem_univ,true_and] using hi
    · intro hj
      have he : e (j-r)=j := by change r+(j-r)=j;abel
      refine ⟨j-r,?_,he⟩
      simpa only [F,Finset.mem_filter,Finset.mem_univ,true_and,
        show r+(j-r)=j from he] using hj
  calc
    _ = (F.map e).card := (Finset.card_map e).symm
    _ = _ := congrArg Finset.card h

theorem exists_balanced_actual_graph_tuple {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (n : ℕ) [NeZero n] :
    ∃ T : Fin n→X→Y, (∀ j,MeasurePreserving (T j) μ ν) ∧
      ∀ y : Y,∀ᵐ x ∂μ,
        graphBudgetCount T x y=graphBudgetFloor n (ν.real {y}) ∨
        graphBudgetCount T x y=graphBudgetFloor n (ν.real {y})+1 := by
  classical
  obtain ⟨U,mU,hU⟩ := exists_uniform_read μ
  let R := (graphicUniformIndex n).prod uniformReal
  letI : Nonempty (Fin n×ℝ) := ⟨(⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩,0)⟩
  obtain ⟨s,ms,hs⟩ := exists_uniform_sample R
  let B := s ∘ U
  have hB : MeasurePreserving B μ R := (⟨ms,hs⟩ : MeasurePreserving s uniformReal R).comp ⟨mU,hU⟩
  obtain ⟨Q,mQ,hQ,hInt⟩ := exists_uniform_interval_sampler ν
  let u (j : Fin n) := graphicRotatedPoint j ∘ B
  have hu (j : Fin n) : MeasurePreserving (u j) μ uniformReal :=
    (graphicRotatedPoint_preserving n j).comp hB
  let T (j : Fin n) := Q ∘ u j
  refine ⟨T,fun j=>(⟨mQ,hQ⟩ : MeasurePreserving Q uniformReal ν).comp (hu j),fun y=>?_⟩
  obtain ⟨l,r,hl,hlr,hr,hlen,hYr⟩ := hInt y
  have hM (j : Fin n) : ∀ᵐ x ∂μ,T j x=y ↔ u j x∈Ioc l r := by
    have H := (hu j).quasiMeasurePreserving.ae hYr
    exact H.mono fun x hx=>Iff.of_eq hx
  have hSnd : MeasurePreserving (Prod.snd : Fin n×ℝ→ℝ) R uniformReal := by
    refine ⟨measurable_snd,?_⟩
    change ((graphicUniformIndex n).prod uniformReal).map Prod.snd=uniformReal
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hBU : ∀ᵐ x ∂μ,(B x).2∈Ioo (0:ℝ) 1 :=
    (hSnd.comp hB).quasiMeasurePreserving.ae ae_uniformReal_between
  filter_upwards [ae_all_iff.mpr hM,hBU] with x hx hUx
  have he : graphBudgetCount T x y = stratifiedIntervalCount n (B x).2 l r := by
    rw [←count_shifted_strata (B x).1 (B x).2 l r]
    have H : ((Finset.univ : Finset (Fin n)).filter (fun j=>T j x=y)) =
        ((Finset.univ : Finset (Fin n)).filter (fun j=>stratifiedPoint (B x).2 ((B x).1+j)∈Ioc l r)) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact hx j
    exact congrArg Finset.card H
  rw [he,←hlen]
  exact stratifiedIntervalCount_bracket n (Nat.pos_of_ne_zero (NeZero.ne n)) hUx hl hlr hr

#print axioms exists_balanced_actual_graph_tuple
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
set_option linter.style.haveILetI false

noncomputable def graphBudgetTV {A : Type*} [MeasurableSpace A]
    (μ ν : Measure A) : ℝ :=
  sSup {r : ℝ | ∃ D : Set A, MeasurableSet D ∧ r=|μ.real D-ν.real D|}

theorem graphBudgetTV_eq_one_sub_meet {A : Type*} [MeasurableSpace A]
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    graphBudgetTV μ ν=1-(μ⊓ν).real univ := by
  have hcut := finite_meet_is_exact_cut μ ν
  have hsum (ρ : Measure A) [IsProbabilityMeasure ρ] {D : Set A} (hD : MeasurableSet D) :
      ρ.real D+ρ.real Dᶜ=1 := by
    rw [measureReal_def,measureReal_def,←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hD,measure_univ,ENNReal.toReal_one]
  have H (D : Set A) (hD : MeasurableSet D) : |μ.real D-ν.real D|≤1-(μ⊓ν).real univ := by
    have h₀ := hcut.1 D hD
    have h₁ := hcut.1 Dᶜ hD.compl
    rw [compl_compl] at h₁
    exact abs_le.mpr ⟨by linarith [hsum ν hD],by linarith [hsum μ hD]⟩
  have he : {r : ℝ | ∃ D : Set A, MeasurableSet D ∧ r=|μ.real D-ν.real D|}.Nonempty :=
    ⟨_,∅,MeasurableSet.empty,rfl⟩
  have hb : BddAbove {r : ℝ | ∃ D : Set A, MeasurableSet D ∧ r=|μ.real D-ν.real D|} :=
    ⟨_,by rintro _ ⟨D,hD,rfl⟩; exact H D hD⟩
  refine le_antisymm (csSup_le he (by rintro _ ⟨D,hD,rfl⟩;exact H D hD)) (le_csSup hb ?_)
  obtain ⟨D,hD,hh⟩ := hcut.2
  have h0 : 0≤1-(μ⊓ν).real univ :=
    sub_nonneg.mpr ((ENNReal.toReal_mono (measure_ne_top μ univ) ((inf_le_left : μ⊓ν≤μ) univ)).trans_eq
      (by rw [measure_univ,ENNReal.toReal_one]))
  refine ⟨D,hD,?_⟩
  have h1 : μ.real D-ν.real D=-(1-(μ⊓ν).real univ) := by linarith [hsum ν hD]
  rw [h1,abs_neg,abs_of_nonneg h0]

theorem graphBudget_restrict_inf {A : Type*} [MeasurableSpace A]
    (μ ν : Measure A) {C : Set A} (hC : MeasurableSet C) :
    (μ⊓ν).restrict C = μ.restrict C ⊓ ν.restrict C := by
  apply le_antisymm
  · exact le_inf (Measure.restrict_mono_measure inf_le_left _) (Measure.restrict_mono_measure inf_le_right _)
  · let γ := μ.restrict C ⊓ ν.restrict C
    have h₀ : γ≤μ := inf_le_left.trans Measure.restrict_le_self
    have h₁ : γ≤ν := inf_le_right.trans Measure.restrict_le_self
    have hγ : γ Cᶜ=0 := measure_mono_null (subset_refl _)
      ((Measure.absolutelyContinuous_of_le (show γ≤μ.restrict C from inf_le_left))
       (by rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty]))
    calc
      _=γ.restrict C := (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hγ)).symm
      _≤_ := Measure.restrict_mono_measure (le_inf h₀ h₁) _

theorem graphBudget_map_inf_embedding {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) {f : A→B} (hf : MeasurableEmbedding f) :
    (μ⊓ν).map f = μ.map f ⊓ ν.map f := by
  apply le_antisymm
  · exact le_inf (Measure.map_mono inf_le_left hf.measurable) (Measure.map_mono inf_le_right hf.measurable)
  · let γ := μ.map f ⊓ ν.map f
    have hc : γ (range f)ᶜ=0 :=
      (Measure.absolutelyContinuous_of_le (show γ≤μ.map f from inf_le_left))
        (by rw [hf.map_apply,preimage_compl,preimage_range,compl_univ,measure_empty])
    have h₀ : γ.comap f≤μ := by
      intro S
      rw [hf.comap_apply,←hf.comap_map μ,hf.comap_apply]
      exact (show γ≤μ.map f from inf_le_left) _
    have h₁ : γ.comap f≤ν := by
      intro S
      rw [hf.comap_apply,←hf.comap_map ν,hf.comap_apply]
      exact (show γ≤ν.map f from inf_le_right) _
    calc
      _=γ.restrict (range f) := (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hc)).symm
      _=(γ.comap f).map f := (hf.map_comap _).symm
      _≤_ := Measure.map_mono (le_inf h₀ h₁) hf.measurable

theorem graphBudget_withDensity_inf {A : Type*} [MeasurableSpace A]
    (μ : Measure A) {f g : A→ℝ≥0∞} (mf : Measurable f) (mg : Measurable g) :
    μ.withDensity (fun x=>min (f x) (g x)) = μ.withDensity f ⊓ μ.withDensity g := by
  let δ := μ.withDensity f ⊓ μ.withDensity g
  let h := fun x=>min (f x) (g x)
  let E := {x | f x≤g x}
  have mE : MeasurableSet E := measurableSet_le mf mg
  have hA (D : Set A) (mD : MeasurableSet D) :
      (μ.withDensity f) (D∩E) = (μ.withDensity h) (D∩E) := by
    rw [withDensity_apply _ (mD.inter mE),withDensity_apply _ (mD.inter mE)]
    apply setLIntegral_congr_fun (mD.inter mE)
    exact fun x hx=>(min_eq_left hx.2).symm
  have hB (D : Set A) (mD : MeasurableSet D) :
      (μ.withDensity g) (D∩Eᶜ) = (μ.withDensity h) (D∩Eᶜ) := by
    rw [withDensity_apply _ (mD.inter mE.compl),withDensity_apply _ (mD.inter mE.compl)]
    apply setLIntegral_congr_fun (mD.inter mE.compl)
    exact fun x hx=>(min_eq_right (le_of_not_ge (show ¬f x≤g x from hx.2))).symm
  refine le_antisymm (le_inf (withDensity_mono (ae_of_all _ fun _=>min_le_left _ _))
    (withDensity_mono (ae_of_all _ fun _=>min_le_right _ _))) (Measure.le_iff.mpr ?_)
  intro D mD
  have H (η : Measure A) : η D=η (D∩E)+η (D∩Eᶜ) := by
    rw [←measure_union (disjoint_left.mpr fun _ h h'=>h'.2 h.2) (mD.inter mE.compl),
      ←inter_union_distrib_left,union_compl_self,inter_univ]
  rw [H δ,H (μ.withDensity h),←hA D mD,←hB D mD]
  exact add_le_add ((show δ≤μ.withDensity f from inf_le_left) _) ((show δ≤μ.withDensity g from inf_le_right) _)

#print axioms graphBudgetTV_eq_one_sub_meet
#print axioms graphBudget_withDensity_inf
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget
set_option linter.style.haveILetI false

noncomputable def graphBudgetAverage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure X) (T : Fin n→X→Y) : Measure (X×Y) :=
  (n:ℝ≥0∞)⁻¹ • Measure.sum (fun j=>μ.map (fun x=>(x,T j x)))

theorem graphBudgetAverage_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure X) (T : Fin n→X→Y) (mT : ∀ j,Measurable (T j))
    {D : Set (X×Y)} (mD : MeasurableSet D) :
    graphBudgetAverage μ T D =
      (n:ℝ≥0∞)⁻¹ * ∑ j,μ ((fun x=>(x,T j x)) ⁻¹' D) := by
  unfold graphBudgetAverage
  rw [Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ mD,tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact Measure.map_apply (measurable_id.prodMk (mT j)) mD

theorem graphBudgetAverage_probability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} [NeZero n] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Fin n→X→Y) (mT : ∀ j,Measurable (T j)) :
    IsProbabilityMeasure (graphBudgetAverage μ T) :=
  ⟨by rw [graphBudgetAverage_apply μ T mT MeasurableSet.univ]
      simp only [preimage_univ,measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast (NeZero.ne n)) (ENNReal.natCast_ne_top _)⟩

noncomputable def graphCountDensity {X Y : Type*} {n : ℕ} (T : Fin n→X→Y) (y : Y) (x : X) : ℝ≥0∞ :=
  (n:ℝ≥0∞)⁻¹*(graphBudgetCount T x y:ℝ≥0∞)

theorem graphCountDensity_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ} (T : Fin n→X→Y) (mT : ∀ j,Measurable (T j)) (y : Y) :
    Measurable (graphCountDensity T y) :=
  measurable_const.mul ((measurable_of_countable (fun k : ℕ=>(k:ℝ≥0∞))).comp
    (graphBudgetCount_measurable T mT y))

theorem graphCountDensity_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ} [NeZero n] (μ : Measure X) (T : Fin n→X→Y)
    (mT : ∀ j,Measurable (T j)) (y : Y) {S : Set X} (_mS : MeasurableSet S) :
    (∫⁻ x in S,graphCountDensity T y x ∂μ) =
      (n:ℝ≥0∞)⁻¹ * ∑ j, μ (S∩(T j)⁻¹' {y}) := by
  classical
  let D (j : Fin n) := (T j)⁻¹' {y}
  have mD (j : Fin n) : MeasurableSet (D j) := (mT j) (measurableSet_singleton y)
  have H (x : X) : (graphBudgetCount T x y:ℝ≥0∞) =
      ∑ j : Fin n,(D j).indicator (fun _=>1) x := by
    simp only [D,indicator_apply,mem_preimage,mem_singleton_iff,graphBudgetCount,Finset.sum_boole]
  rw [show graphCountDensity T y=(fun x=>(n:ℝ≥0∞)⁻¹ * ∑ j : Fin n,(D j).indicator (fun _=>1) x)
    from funext fun x=>congrArg ((n:ℝ≥0∞)⁻¹ * ·) (H x)]
  rw [lintegral_const_mul' _ _ (by simp [ENNReal.inv_eq_top,NeZero.ne n])]
  congr 1
  rw [lintegral_finsetSum _ (fun j _=>measurable_const.indicator (mD j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_indicator (mD j),lintegral_const,one_mul,Measure.restrict_apply_univ,
    Measure.restrict_apply (mD j),inter_comm]
  
theorem graphBudgetAverage_restrict_column {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ} [NeZero n] (μ : Measure X) (T : Fin n→X→Y)
    (mT : ∀ j,Measurable (T j)) (y : Y) :
    (graphBudgetAverage μ T).restrict (univ×ˢ{y}) =
      (μ.withDensity (graphCountDensity T y)).map (fun x=>(x,y)) := by
  ext1 C mC
  have hφ : Measurable (fun x : X=>(x,y)) := measurable_id.prodMk measurable_const
  rw [Measure.restrict_apply mC,graphBudgetAverage_apply μ T mT
      (mC.inter (MeasurableSet.univ.prod (measurableSet_singleton y))),Measure.map_apply hφ mC,
    withDensity_apply _ (hφ mC),graphCountDensity_lintegral μ T mT y (hφ mC)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext x
  simp only [mem_preimage,mem_inter_iff,mem_prod,mem_univ,mem_singleton_iff,true_and]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨by rwa [←h'],h'⟩
  · rintro ⟨h,h'⟩
    exact ⟨by rwa [h'],h'⟩

theorem graphProduct_restrict_column {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (y : Y) :
    (μ.prod ν).restrict (univ×ˢ{y}) =
      (μ.withDensity (fun _=>ν {y})).map (fun x=>(x,y)) := by
  rw [←Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_singleton,Measure.prod_smul_right,
    Measure.prod_dirac,withDensity_const,Measure.map_smul]
  exact (measurable_id.prodMk measurable_const).aemeasurable

theorem graphicBudgetAverage_column_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ} [NeZero n] (μ : Measure X) (ν : Measure Y) (T : Fin n→X→Y)
    (hT : ∀ j,MeasurePreserving (T j) μ ν) (y : Y) :
    (∫⁻ x, graphCountDensity T y x ∂μ)=ν {y} := by
  have h := graphCountDensity_lintegral μ T (fun j=>(hT j).measurable) y MeasurableSet.univ
  rw [setLIntegral_univ] at h
  have he (j : Fin n) : μ (univ ∩ (T j) ⁻¹' {y})=ν {y} := by
    rw [univ_inter,←Measure.map_apply (hT j).measurable (measurableSet_singleton y),(hT j).map_eq]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast (NeZero.ne n)) (ENNReal.natCast_ne_top _),one_mul] at h
  exact h

#print axioms graphBudgetAverage_restrict_column
#print axioms graphicBudgetAverage_column_mass
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget
set_option linter.style.haveILetI false

abbrev graphMassAtom {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) :=
  {y : Y // ν {y}≠0}

theorem graphMassAtom_countable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [SFinite ν] : Countable (graphMassAtom ν) := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=ν) (fun y : Y=>measurableSet_singleton y)
    (fun _ _ h=>disjoint_singleton.mpr h)
  exact Set.countable_coe_iff.mpr (h.mono fun _ hy=>pos_iff_ne_zero.mpr hy)

theorem graphMassAtom_measure_decomposition {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    Summable (fun y : graphMassAtom ν=>ν.real {y.val}) ∧
      (∑' y : graphMassAtom ν, ν.real {y.val}) =
        1-ν.real {y : Y | ν {y}≠0}ᶜ := by
  letI : Countable (graphMassAtom ν) := graphMassAtom_countable ν
  let A := {y : Y | ν {y}≠0}
  have hA : A.Countable := Set.countable_coe_iff.mp (inferInstanceAs (Countable (graphMassAtom ν)))
  have hAD : Pairwise (Disjoint on (fun y : graphMassAtom ν=>({y.val} : Set Y))) :=
    fun x y h=>disjoint_singleton.mpr (fun h' =>h (Subtype.ext h'))
  have hAU : (⋃ y : graphMassAtom ν,({y.val} : Set Y))=A := by
    ext y
    simp only [mem_iUnion,mem_singleton_iff]
    exact ⟨fun ⟨z,hz⟩=>hz ▸ z.2,fun hy=>⟨⟨y,hy⟩,rfl⟩⟩
  have hSum : (∑' y : graphMassAtom ν,ν {y.val})=ν A := by
    rw [←hAU,measure_iUnion hAD (fun _=>measurableSet_singleton _)]
  have hSumR : (∑' y : graphMassAtom ν,ν.real {y.val})=ν.real A := by
    rw [show ν.real A=(ν A).toReal from rfl,←hSum,ENNReal.tsum_toReal_eq (fun _=>measure_ne_top _ _)]
    rfl
  have hh : ν.real A+ν.real Aᶜ=1 := by
    rw [measureReal_def,measureReal_def,←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hA.measurableSet,measure_univ,ENNReal.toReal_one]
  exact ⟨ENNReal.summable_toReal (hSum.trans_ne (measure_ne_top _ _)),by rw [hSumR];linarith⟩

theorem graphBudgetAverage_overlap_atomic {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {n : ℕ} [NeZero n]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : Fin n→X→Y) (mT : ∀ j,Measurable (T j)) :
    let γ := μ.prod ν ⊓ graphBudgetAverage μ T
    γ univ=∑' y : graphMassAtom ν,γ (univ×ˢ{y.val}) := by
  classical
  let L := graphBudgetAverage μ T
  let P := μ.prod ν
  let γ := P⊓L
  change γ univ=∑' y : graphMassAtom ν,γ (univ×ˢ{y.val})
  letI : Countable (graphMassAtom ν) := graphMassAtom_countable ν
  let A := {y : Y | ν {y}≠0}
  have hA : A.Countable := Set.countable_coe_iff.mp (inferInstanceAs (Countable (graphMassAtom ν)))
  let V : Set (X×Y) := univ×ˢA
  let G : Set (X×Y) := ⋃ j, {z : X×Y | z.2=T j z.1}
  have mG : MeasurableSet G := MeasurableSet.iUnion fun j=>
    measurableSet_eq_fun measurable_snd ((mT j).comp measurable_fst)
  have mV : MeasurableSet V := MeasurableSet.univ.prod hA.measurableSet
  have hLG : L Gᶜ=0 := by
    rw [show L=graphBudgetAverage μ T from rfl,graphBudgetAverage_apply μ T mT mG.compl]
    have he (j : Fin n) : (fun x=>(x,T j x)) ⁻¹' Gᶜ=∅ := by
      ext x
      simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false,iff_false,not_not]
      exact mem_iUnion.mpr ⟨j,rfl⟩
    simp_rw [he,measure_empty,Finset.sum_const_zero,mul_zero]
  have hPG : P (G∩Vᶜ)=0 := by
    rw [show P=μ.prod ν from rfl,Measure.prod_apply (mG.inter mV.compl)]
    have hsec (x : X) : ν (Prod.mk x ⁻¹' (G∩Vᶜ))=0 := by
      have hsub : Prod.mk x ⁻¹' (G∩Vᶜ) ⊆ ⋃ j : Fin n, ({T j x} : Set Y) ∩ Aᶜ := by
        rintro y ⟨hy,hy'⟩
        obtain ⟨j,hj⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨j,hj,fun hyA=>hy' ⟨trivial,hyA⟩⟩
      refine measure_mono_null hsub (measure_iUnion_null fun j=>?_ )
      by_cases hT : T j x∈A
      · rw [show ({T j x} : Set Y) ∩ Aᶜ=∅ by ext y; simp [hT]]
        exact measure_empty
      · exact measure_mono_null inter_subset_left (by simpa [A] using hT)
    simp only [hsec,lintegral_zero]
  have hγ : γ Vᶜ=0 := by
    have h₀ : γ Gᶜ=0 := (Measure.absolutelyContinuous_of_le (show γ≤L from inf_le_right)) hLG
    have h₁ : γ (G∩Vᶜ)=0 := (Measure.absolutelyContinuous_of_le (show γ≤P from inf_le_left)) hPG
    exact measure_mono_null (fun z hz=>by
      by_cases h : z∈G
      · exact Or.inl ⟨h,hz⟩
      · exact Or.inr h) (measure_union_null h₁ h₀)
  have hV : V=⋃ y : graphMassAtom ν,(univ×ˢ({y.val} : Set Y)) := by
    ext z
    simp only [V,mem_prod,mem_univ,true_and,mem_iUnion,mem_singleton_iff]
    exact ⟨fun hz=>⟨⟨z.2,hz⟩,rfl⟩,fun ⟨y,hy⟩=>hy.symm ▸ y.2⟩
  have hd : Pairwise (Disjoint on (fun y : graphMassAtom ν=>(univ×ˢ({y.val} : Set Y) : Set (X×Y)))) :=
    fun i j h=>disjoint_left.mpr (fun _ hi hj=>h (Subtype.ext (hi.2.symm.trans hj.2)))
  rw [←measure_add_measure_compl mV,hγ,add_zero,hV,measure_iUnion hd
    (fun _=>MeasurableSet.univ.prod (measurableSet_singleton _))]

theorem graphBudgetOverlap_column {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {n : ℕ} [NeZero n]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : Fin n→X→Y) (mT : ∀ j,Measurable (T j)) (y : Y) :
    (μ.prod ν ⊓ graphBudgetAverage μ T) (univ×ˢ{y}) =
      ∫⁻ x, min (ν {y}) (graphCountDensity T y x) ∂μ := by
  let D : Set (X×Y) := univ×ˢ{y}
  have mD : MeasurableSet D := MeasurableSet.univ.prod (measurableSet_singleton y)
  let f : X→X×Y := fun x=>(x,y)
  have hf : MeasurableEmbedding f :=
    (MeasurableEquiv.prodComm : Y×X ≃ᵐ X×Y).measurableEmbedding.comp (measurableEmbedding_prodMk_left y)
  rw [←Measure.restrict_apply_univ (s:=D),graphBudget_restrict_inf _ _ mD,
    graphProduct_restrict_column μ ν y,graphBudgetAverage_restrict_column μ T mT y]
  change (((μ.withDensity (fun _=>ν {y})).map f) ⊓
    ((μ.withDensity (graphCountDensity T y)).map f)) univ=_
  rw [←graphBudget_map_inf_embedding _ _ hf,←graphBudget_withDensity_inf μ measurable_const
    (graphCountDensity_measurable T mT y),Measure.map_apply hf.measurable MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]

#print axioms graphMassAtom_measure_decomposition
#print axioms graphBudgetAverage_overlap_atomic
#print axioms graphBudgetOverlap_column
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget

theorem graphCountDensity_ne_top {X Y : Type*} {n : ℕ} [NeZero n]
    (T : Fin n→X→Y) (y : Y) (x : X) : graphCountDensity T y x≠∞ :=
  ENNReal.mul_ne_top (by simp [ENNReal.inv_eq_top,NeZero.ne n]) (ENNReal.natCast_ne_top _)

theorem graphCountDensity_toReal {X Y : Type*} {n : ℕ}
    (T : Fin n→X→Y) (y : Y) (x : X) :
    (graphCountDensity T y x).toReal=(graphBudgetCount T x y:ℝ)/n := by
  rw [graphCountDensity,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,div_eq_mul_inv,mul_comm]

noncomputable def graphAtomOverlap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure X) (ν : Measure Y) (T : Fin n→X→Y) (y : Y) : ℝ :=
  ∫ x, min (ν.real {y}) ((graphBudgetCount T x y:ℝ)/n) ∂μ

noncomputable def graphAtomDeficit (n : ℕ) (v : ℝ) : ℝ :=
  graphBudgetFraction n v*(1-graphBudgetFraction n v)

theorem graphAtomOverlap_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure X) (ν : Measure Y) (T : Fin n→X→Y) (y : Y) :
    0≤graphAtomOverlap μ ν T y :=
  integral_nonneg (fun _=>le_min measureReal_nonneg (by positivity))

theorem graphAtomDeficit_bounds {n : ℕ} {v : ℝ} (hv : 0≤v) :
    0≤graphAtomDeficit n v ∧ graphAtomDeficit n v≤(n:ℝ)*v := by
  have hr := graphBudgetFraction_bounds (n:=n) hv
  refine ⟨mul_nonneg hr.1 (sub_nonneg.mpr hr.2.le),?_⟩
  calc
    _≤graphBudgetFraction n v := by
      unfold graphAtomDeficit
      nlinarith [mul_self_nonneg (graphBudgetFraction n v)]
    _≤_ := sub_le_self _ (Nat.cast_nonneg _)

theorem graphAtomOverlap_chord {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ} [NeZero n]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (T : Fin n→X→Y) (hT : ∀ j,MeasurePreserving (T j) μ ν) (y : Y) :
    graphAtomOverlap μ ν T y ≤ ν.real {y}-graphAtomDeficit n (ν.real {y})/n ∧
      ((∀ᵐ x ∂μ,
        graphBudgetCount T x y=graphBudgetFloor n (ν.real {y}) ∨
        graphBudgetCount T x y=graphBudgetFloor n (ν.real {y})+1) →
        graphAtomOverlap μ ν T y = ν.real {y}-graphAtomDeficit n (ν.real {y})/n) := by
  let v := ν.real {y}
  let b := graphBudgetFloor n v
  let r := graphBudgetFraction n v
  let k := fun x=>graphBudgetCount T x y
  let t := fun x=>((k x:ℕ):ℝ)/n
  let u := fun x=>(b:ℝ)/n*(1-r)+r*t x
  have hv : 0≤v := measureReal_nonneg
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hCountM := graphBudgetCount_measurable T (fun j=>(hT j).measurable) y
  have mt : Measurable t :=
    ((measurable_of_countable (fun j : ℕ=>(j:ℝ))).comp hCountM).div_const _
  have htb (x : X) : t x∈Icc (0:ℝ) 1 := by
    refine ⟨by dsimp [t];positivity,?_⟩
    have h : (k x:ℝ)≤n := by exact_mod_cast graphBudgetCount_le T x y
    exact (div_le_iff₀ hn').2 (by simpa using h)
  have htI : Integrable t μ := Integrable.of_bound mt.aestronglyMeasurable 1
    (ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (htb x).1];exact (htb x).2)
  have hminI : Integrable (fun x=>min v (t x)) μ :=
    Integrable.of_bound (measurable_const.min mt).aestronglyMeasurable v
      (ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (le_min hv (htb x).1)];exact min_le_left _ _)
  have htu : (∫ x,t x ∂μ)=v := by
    have h := integral_toReal (μ:=μ) (graphCountDensity_measurable T (fun j=>(hT j).measurable) y).aemeasurable
      (ae_of_all _ fun x=>lt_top_iff_ne_top.mpr (graphCountDensity_ne_top T y x))
    rw [graphicBudgetAverage_column_mass μ ν T hT y] at h
    simpa only [t,k,v,measureReal_def,graphCountDensity_toReal] using h
  have hUI : Integrable u μ := (integrable_const _).add (htI.const_mul r)
  have hu x : u x=((b:ℝ)+r*((k x:ℝ)-b))/n := by dsimp only [u,t];ring
  have huI : (∫ x,u x ∂μ)=v-graphAtomDeficit n v/n := by
    calc
      _=(b:ℝ)/n*(1-r)+r*v := by
        dsimp only [u]
        rw [integral_add (integrable_const _) (htI.const_mul r),integral_const,
          measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul,htu]
      _=_ := by
        have hR : (n:ℝ)*v=(b:ℝ)+r := by dsimp [r,graphBudgetFraction,b];ring
        have hR' := congrArg (fun x : ℝ=>r*x) hR
        change (b:ℝ)/n*(1-r)+r*v=v-r*(1-r)/n
        field_simp
        nlinarith
  refine ⟨(integral_mono hminI hUI (fun x=>?_)).trans_eq huI,fun h=>?_⟩
  · rw [hu]
    exact graphBudget_chord hn hv (k x)
  · have he : (fun x=>min v (t x)) =ᵐ[μ] u := by
      filter_upwards [h] with x hx
      rw [hu]
      exact graphBudget_chord_eq hn hv (k x) hx
    exact (integral_congr_ae he).trans huI

theorem graphBudgetOverlap_column_real {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {n : ℕ} [NeZero n]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : Fin n→X→Y) (mT : ∀ j,Measurable (T j)) (y : Y) :
    (μ.prod ν ⊓ graphBudgetAverage μ T).real (univ×ˢ{y}) = graphAtomOverlap μ ν T y := by
  rw [measureReal_def,graphBudgetOverlap_column μ ν T mT y]
  have h := integral_toReal (μ:=μ) ((measurable_const.min (graphCountDensity_measurable T mT y))).aemeasurable
    (ae_of_all _ fun x=>lt_top_iff_ne_top.mpr
      (ne_top_of_le_ne_top (measure_ne_top ν {y}) (min_le_left _ _)))
  exact h.symm.trans (integral_congr_ae (ae_of_all _ fun x=>by
    change (min (ν {y}) (graphCountDensity T y x)).toReal =
      min (ν.real {y}) ((graphBudgetCount T x y:ℝ)/n)
    rw [ENNReal.toReal_min (measure_ne_top ν {y}) (graphCountDensity_ne_top T y x),
      graphCountDensity_toReal]
    rfl))

#print axioms graphAtomOverlap_chord
#print axioms graphBudgetOverlap_column_real
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget
set_option linter.style.haveILetI false

noncomputable def independentGraphBudgetValue {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (n : ℕ) : ℝ :=
  ν.real {y : Y | ν {y}≠0}ᶜ +
    (∑' y : graphMassAtom ν,graphAtomDeficit n (ν.real {y.val}))/n

theorem graphBudgetFraction_eq_fract (n : ℕ) {v : ℝ} (hv : 0≤v) :
    graphBudgetFraction n v=Int.fract ((n:ℝ)*v) := by
  unfold graphBudgetFraction graphBudgetFloor Int.fract
  rw [natCast_floor_eq_intCast_floor (by positivity)]

set_option maxHeartbeats 1200000 in
theorem independentGraphBudget_value_comparison {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] {n : ℕ} [NeZero n]
    (T : Fin n→X→Y) (hT : ∀ j,MeasurePreserving (T j) μ ν) :
    independentGraphBudgetValue ν n≤graphBudgetTV (μ.prod ν) (graphBudgetAverage μ T) ∧
    ((∀ y : Y,∀ᵐ x ∂μ,graphBudgetCount T x y=graphBudgetFloor n (ν.real {y}) ∨
          graphBudgetCount T x y=graphBudgetFloor n (ν.real {y})+1) →
      graphBudgetTV (μ.prod ν) (graphBudgetAverage μ T)=independentGraphBudgetValue ν n) := by
  letI : Countable (graphMassAtom ν) := graphMassAtom_countable ν
  let mT (j : Fin n) := (hT j).measurable
  let P := μ.prod ν
  let Q := graphBudgetAverage μ T
  let γ := P⊓Q
  letI : IsProbabilityMeasure Q := graphBudgetAverage_probability μ T mT
  have hγ : γ univ=∑' y : graphMassAtom ν,γ (univ×ˢ{y.val}) := graphBudgetAverage_overlap_atomic μ ν T mT
  let S := fun y : graphMassAtom ν=>graphAtomOverlap μ ν T y.val
  let v := fun y : graphMassAtom ν=>ν.real {y.val}
  let Δ := fun y : graphMassAtom ν=>graphAtomDeficit n (v y)
  let d := fun y : graphMassAtom ν=>Δ y/n
  let β := ν.real {y : Y | ν {y}≠0}ᶜ
  have hReal (y : graphMassAtom ν) : γ.real (univ×ˢ{y.val})=S y :=
    graphBudgetOverlap_column_real μ ν T mT y.val
  have hTV : graphBudgetTV P Q=1-∑' y,S y := by
    have hM : γ.real univ=∑' y,S y := by
      calc
        _=(∑' y : graphMassAtom ν,γ (univ×ˢ{y.val})).toReal := congrArg ENNReal.toReal hγ
        _=∑' y : graphMassAtom ν, γ.real (univ×ˢ{y.val}) :=
          ENNReal.tsum_toReal_eq (fun _=>measure_ne_top γ _)
        _=_ := tsum_congr hReal
    calc
      _=1-γ.real univ := graphBudgetTV_eq_one_sub_meet P Q
      _=_ := congrArg (fun w : ℝ=>1-w) hM
  obtain ⟨hv,hvsum⟩ := graphMassAtom_measure_decomposition ν
  have hDelta : Summable Δ :=
    Summable.of_nonneg_of_le (fun _=>(graphAtomDeficit_bounds measureReal_nonneg).1)
      (fun _=>(graphAtomDeficit_bounds measureReal_nonneg).2) (hv.mul_left (n:ℝ))
  have hD : Summable d := hDelta.div_const _
  have hVd : Summable (fun y=>v y-d y) := hv.sub hD
  have hEvery (y : graphMassAtom ν) : S y≤v y-d y :=
    (graphAtomOverlap_chord μ ν T hT y.val).1
  have hS : Summable S :=
    Summable.of_nonneg_of_le (fun y=>graphAtomOverlap_nonneg μ ν T y.val)
      (fun y=>(hEvery y).trans (sub_le_self _ (div_nonneg
        (graphAtomDeficit_bounds measureReal_nonneg).1 (Nat.cast_nonneg _)))) hv
  have hSum : (∑' y,(v y-d y))=1-independentGraphBudgetValue ν n := by
    rw [hv.tsum_sub hD]
    change (∑' y,v y)-(∑' y,Δ y/n)=1-(β+(∑' y,Δ y)/n)
    rw [tsum_div_const,hvsum]
    ring
  refine ⟨?_,fun hB=>?_⟩
  · change independentGraphBudgetValue ν n≤graphBudgetTV P Q
    have hh := hS.tsum_le_tsum hEvery hVd
    rw [hSum] at hh
    rw [hTV]
    linarith
  · have hEq (y : graphMassAtom ν) : S y=v y-d y :=
      (graphAtomOverlap_chord μ ν T hT y.val).2 (hB y.val)
    change graphBudgetTV P Q=independentGraphBudgetValue ν n
    rw [hTV,tsum_congr hEq,hSum,sub_sub_cancel]

/-- Printed 10.3.1: exact minimum over averages of n actual graph laws,
with both marginals fixed. -/
theorem printed_independent_observations_10_3_1 {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (n : ℕ) (hn : 0<n) :
    IsLeast {v : ℝ | ∃ T : Fin n→X→Y, (∀ j,MeasurePreserving (T j) μ ν) ∧
      graphBudgetTV (μ.prod ν) (graphBudgetAverage μ T)=v}
      (ν.real {y : Y | ν {y}≠0}ᶜ+
        (∑' y : graphMassAtom ν,Int.fract ((n:ℝ)*ν.real {y.val}) *
          (1-Int.fract ((n:ℝ)*ν.real {y.val})))/n) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : Nonempty X := by
    by_contra! hEmpty
    have he : (univ : Set X)=∅ := by ext x; exact (hEmpty.false x).elim
    exact zero_ne_one ((measure_empty (μ:=μ)).symm.trans (he ▸ measure_univ))
  have hV : independentGraphBudgetValue ν n =
      ν.real {y : Y | ν {y}≠0}ᶜ+
        (∑' y : graphMassAtom ν,Int.fract ((n:ℝ)*ν.real {y.val}) *
          (1-Int.fract ((n:ℝ)*ν.real {y.val})))/n := by
    have h (y : graphMassAtom ν) : graphBudgetFraction n (ν.real {y.val}) =
        Int.fract ((n:ℝ)*ν.real {y.val}) :=
      graphBudgetFraction_eq_fract n measureReal_nonneg
    unfold independentGraphBudgetValue graphAtomDeficit
    simp only [h]
  rw [←hV]
  constructor
  · obtain ⟨T,hT,hB⟩ := exists_balanced_actual_graph_tuple μ ν n
    exact ⟨T,hT,(independentGraphBudget_value_comparison μ ν T hT).2 hB⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact (independentGraphBudget_value_comparison μ ν T hT).1

#print axioms printed_independent_observations_10_3_1
end InvariantsUniversality.Transport.IndependentGraphBudget
