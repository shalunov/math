module
public import EPiToken
public import BookLookup
public import ChartParameters
public import Mathlib.Logic.Encodable.Pi
public import BookEThree
public import AnalyticHull
public import LNEnumerate
public import TauKU
public import Mathlib.Topology.MetricSpace.Perfect
@[expose] public section
open Set Function Filter MeasureTheory
open scoped Topology
set_option linter.style.haveILetI false
namespace InvariantsUniversality.EPiTrace
open EPiToken CubeTrace ChartTable
abbrev Row (B : Type*) (i : ℕ) := Level B (i+1)
abbrev Rows (B : Type*) (n : ℕ) := ∀ i : Fin (n+2), Row B i.val
abbrev Ind (n : ℕ) := Fin (n+1) → ℕ
abbrev Values (B : Type*) (n : ℕ) := ∀ i : Fin (n+1), Row B i.val
abbrev Bits (n : ℕ) := ℕ → Ind n → Bool

def rawPrefix {B : Type*} (x : Tower B) (n : ℕ) : Rows B n := fun i => x i.val

def evalTuple {B : Type*} {n : ℕ} (r : Rows B n) (j : Ind n) : Values B n :=
  fun i => r i.succ (j i)


theorem standardLevel {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] (n : ℕ) :
    StandardBorelSpace (Level B n) := by
  induction n with
  | zero => exact (inferInstance : StandardBorelSpace B)
  | succ n ih =>
    change StandardBorelSpace (ℕ → Level B n)
    infer_instance

local instance {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] (n : ℕ) :
    StandardBorelSpace (Level B n) := standardLevel n

theorem measurableSet_range_eq {C D : Type*} [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableEq D] {f g : C → ℕ → D} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | range (f x) = range (g x)} := by
  rw [show {x | range (f x) = range (g x)} =
      (⋂ j : ℕ, ⋃ l : ℕ, {x | f x j = g x l}) ∩
      (⋂ j : ℕ, ⋃ l : ℕ, {x | g x j = f x l}) by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion]
    constructor
    · intro h
      exact ⟨fun j => let ⟨l,hl⟩ := h ▸ mem_range_self (f := f x) j; ⟨l,hl.symm⟩,
        fun j => let ⟨l,hl⟩ := h.symm ▸ mem_range_self (f := g x) j; ⟨l,hl.symm⟩⟩
    · rintro ⟨h1,h2⟩
      apply Subset.antisymm
      · rintro _ ⟨j,rfl⟩
        obtain ⟨l,hl⟩ := h1 j
        exact ⟨l,hl.symm⟩
      · rintro _ ⟨j,rfl⟩
        obtain ⟨l,hl⟩ := h2 j
        exact ⟨l,hl.symm⟩]
  exact (MeasurableSet.iInter fun j => MeasurableSet.iUnion fun l =>
    measurableSet_eq_fun ((measurable_pi_apply j).comp hf) ((measurable_pi_apply l).comp hg)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iUnion fun l =>
      measurableSet_eq_fun ((measurable_pi_apply j).comp hg) ((measurable_pi_apply l).comp hf))

theorem measurableSet_mem_range {C D : Type*} [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableEq D] {f : C → D} {g : C → ℕ → D} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x ∈ range (g x)} := by
  rw [show {x | f x ∈ range (g x)} = ⋃ j : ℕ, {x | g x j = f x} by ext x; simp]
  exact MeasurableSet.iUnion fun j => measurableSet_eq_fun ((measurable_pi_apply j).comp hg) hf


private theorem measurable_varying {A D I : Type*} [MeasurableSpace A] [MeasurableSpace D]
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {v : I → A → D} (hv : ∀ i, Measurable (v i))
    {i : A → I} (hi : Measurable i) : Measurable (fun x => v (i x) x) := by
  intro U hU
  rw [show (fun x => v (i x) x) ⁻¹' U = ⋃ k, {x | i x = k} ∩ (v k ⁻¹' U) by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨i x,rfl,hx⟩
    · intro hx
      obtain ⟨k,hik,h⟩ := mem_iUnion.mp hx
      change i x = k at hik
      simpa only [mem_preimage,hik] using h]
  exact MeasurableSet.iUnion fun k => (hi (measurableSet_singleton k)).inter (hv k hU)


theorem epi_refl {B : Type*} (x : EPiDomain B) : epi x x := fun _ => rfl
theorem epi_symm {B : Type*} {x y : EPiDomain B} (h : epi x y) : epi y x := fun i => (h i).symm

theorem exists_matching_indices {B : Type*} {x y : EPiDomain B} (h : epi x y)
    {n : ℕ} (j : Ind n) :
    ∃ l : Ind n, evalTuple (rawPrefix x.val n) j = evalTuple (rawPrefix y.val n) l := by
  have hm (i : Fin (n+1)) : x.val (i.val+1) (j i) ∈ range (y.val (i.val+1)) :=
    h (i.val+1) ▸ mem_range_self (j i)
  choose l hl using hm
  exact ⟨l,funext fun i => (hl i).symm⟩


theorem epi_trans {B : Type*} {x y z : EPiDomain B} (h : epi x y) (j : epi y z) :
    epi x z := fun i => (h i).trans (j i)

theorem measurableSet_valid {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] :
    MeasurableSet {x : Tower B | valid x} := by
  rw [show {x : Tower B | valid x} =
    ⋂ i : ℕ, {x | x i ∈ range (x (i+1))} ∩
      (⋂ j : ℕ, {x | range (x (i+1) j) = range (x i)}) by ext x; simp [valid]]
  refine MeasurableSet.iInter fun i => ?_
  exact (measurableSet_mem_range (measurable_pi_apply i) (measurable_pi_apply (i+1))).inter
    (MeasurableSet.iInter fun j => measurableSet_range_eq
      ((measurable_pi_apply j).comp (measurable_pi_apply (i+1))) (measurable_pi_apply i))

theorem standardEPi {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] :
    StandardBorelSpace (EPiDomain B) :=
  (measurableSet_valid (B := B)).standardBorel

theorem measurableSet_epi {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] :
    MeasurableSet {xy : EPiDomain B × EPiDomain B | epi xy.1 xy.2} := by
  rw [show {xy : EPiDomain B × EPiDomain B | epi xy.1 xy.2} =
    ⋂ i : ℕ, {xy | range (xy.1.val i) = range (xy.2.val i)} by ext xy; simp [epi]]
  exact MeasurableSet.iInter fun i => measurableSet_range_eq
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst))
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd))

/-- The literal raw orbit is the product of the next-row rosters. -/
theorem eq_class_iff_entries {B : Type*} (x : EPiDomain B) (v : Tower B) :
    (∃ hv : valid v, epi ⟨v,hv⟩ x) ↔ ∀ i, v i ∈ range (x.val (i+1)) := by
  constructor
  · rintro ⟨hv,he⟩ i
    exact he (i+1) ▸ (hv i).1
  · intro hr
    have hs (i : ℕ) : range (v i) = range (x.val i) := by
      obtain ⟨j,hj⟩ := hr i
      rw [← hj]
      exact (x.property i).2 j
    have hv : valid v := by
      intro i
      refine ⟨(hs (i+1)).symm ▸ hr i,fun j => ?_⟩
      have hmem : v (i+1) j ∈ range (x.val (i+1)) :=
        hs (i+1) ▸ mem_range_self j
      obtain ⟨k,hk⟩ := hmem
      rw [← hk,hs i]
      exact (x.property i).2 k
    exact ⟨hv,hs⟩

def chartRaw {B : Type*} (x : EPiDomain B) (z : ℕ → ℕ) : Tower B :=
  fun i => x.val (i+1) (z i)

theorem chartRaw_valid {B : Type*} (x : EPiDomain B) (z : ℕ → ℕ) :
    valid (chartRaw x z) :=
  ((eq_class_iff_entries x (chartRaw x z)).mpr fun i => mem_range_self (z i)).choose

def chart {B : Type*} (x : EPiDomain B) (z : ℕ → ℕ) : EPiDomain B :=
  ⟨chartRaw x z,chartRaw_valid x z⟩

theorem chart_epi {B : Type*} (x : EPiDomain B) (z : ℕ → ℕ) : epi (chart x z) x :=
  fun i => (x.property i).2 (z i)

theorem measurable_chart {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {x : P → EPiDomain B} (hx : Measurable x) :
    Measurable (fun w : P × (ℕ → ℕ) => chart (x w.1) w.2) := by
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr fun i => ?_
  exact measurable_varying (fun j => (measurable_pi_apply j).comp
      ((measurable_pi_apply (i+1)).comp (measurable_subtype_coe.comp (hx.comp measurable_fst))))
    ((measurable_pi_apply i).comp measurable_snd)

def RosterRow {B : Type*} (x : EPiDomain B) (i : ℕ) :=
  {r : Row B i // r ∈ range (x.val (i+1))}

instance {B : Type*} (x : EPiDomain B) (i : ℕ) : TopologicalSpace (RosterRow x i) := ⊥
instance {B : Type*} (x : EPiDomain B) (i : ℕ) : DiscreteTopology (RosterRow x i) := ⟨rfl⟩

def rosterVal {B : Type*} {x : EPiDomain B} {i : ℕ} (r : RosterRow x i) : Row B i := r.val

theorem rosterVal_injective {B : Type*} {x : EPiDomain B} {i : ℕ} :
    Injective (rosterVal (x := x) (i := i)) := fun _ _ h => Subtype.ext h

def rosterEnum {B : Type*} {x a : EPiDomain B} (h : epi a x) (i j : ℕ) : RosterRow x i :=
  ⟨a.val (i+1) j,h (i+1) ▸ mem_range_self j⟩

theorem rosterEnum_surjective {B : Type*} {x a : EPiDomain B} (h : epi a x) (i : ℕ) :
    Surjective (rosterEnum h i) := by
  intro r
  have hr : rosterVal r ∈ range (a.val (i+1)) := by
    rw [h (i+1)]
    exact r.property
  obtain ⟨j,hj⟩ := hr
  exact ⟨j,rosterVal_injective hj⟩

def rosterPoint {B : Type*} {x : EPiDomain B} (r : ∀ i, RosterRow x i) : EPiDomain B :=
  ⟨fun i => rosterVal (r i),
    ((eq_class_iff_entries x _).mpr fun i => (r i).property).choose⟩

theorem rosterPoint_epi {B : Type*} {x : EPiDomain B} (r : ∀ i, RosterRow x i) :
    epi (rosterPoint r) x :=
  ((eq_class_iff_entries x _).mpr fun i => (r i).property).choose_spec

theorem measurable_rosterPoint {B : Type*} [MeasurableSpace B] (x : EPiDomain B) :
    @Measurable (∀ i, RosterRow x i) (EPiDomain B) (borel _) inferInstance rosterPoint := by
  letI : MeasurableSpace (∀ i, RosterRow x i) := borel _
  letI : BorelSpace (∀ i, RosterRow x i) := ⟨rfl⟩
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr fun i => ?_
  letI : MeasurableSpace (RosterRow x i) := borel _
  letI : BorelSpace (RosterRow x i) := ⟨rfl⟩
  haveI : Countable (RosterRow x i) := (Set.countable_range (x.val (i+1))).to_subtype
  haveI : MeasurableSingletonClass (RosterRow x i) :=
    ⟨fun _ => (isOpen_discrete _).measurableSet⟩
  exact (measurable_of_countable (rosterVal (x := x) (i := i))).comp (continuous_apply i).measurable

open AnchorLookup HKLEmbedding

abbrev Compatible {P B : Type*} (h : P → EPiDomain B) :=
  {yp : EPiDomain B × P | epi yp.1 (h yp.2)}

def anchoredChart {P B : Type*} {h : P → EPiDomain B}
    (p : P) (x : EPiDomain B) (a : epi x (h p)) (z : ℕ → ℕ) : Compatible h :=
  ⟨(chart x z,p),epi_trans (chart_epi x z) a⟩

theorem measurable_anchoredChart {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {h : P → EPiDomain B} {x : P → EPiDomain B} (hx : Measurable x)
    (a : ∀ p, epi (x p) (h p)) :
    Measurable (fun v : P × (ℕ → ℕ) => anchoredChart v.1 (x v.1) (a v.1) v.2) :=
  ((measurable_chart hx).prodMk measurable_fst).subtype_mk

theorem measurable_anchoredSlice {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {h : P → EPiDomain B} (p : P) (x : EPiDomain B) (a : epi x (h p)) :
    Measurable (anchoredChart p x a) := by
  have hp : Measurable (fun z : (ℕ → ℕ) => (p,z)) := measurable_const.prodMk measurable_id
  exact (((measurable_chart (measurable_const : Measurable (fun _ : P => x))).comp hp).prodMk
    measurable_const).subtype_mk

theorem trace_anchored_transport {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {h : P → EPiDomain B} {c : Compatible h → JPCube.Cantor} (hc : Measurable c)
    (p : P) {x y : EPiDomain B} (a : epi x (h p)) (b : epi y (h p))
    (n k : ℕ) {j l : Ind n}
    (he : evalTuple (rawPrefix x.val n) j = evalTuple (rawPrefix y.val n) l) :
    trace (c ∘ anchoredChart p x a) k j ↔ trace (c ∘ anchoredChart p y b) k l := by
  letI : MeasurableSpace (∀ i, RosterRow x i) := borel _
  haveI : BorelSpace (∀ i, RosterRow x i) := ⟨rfl⟩
  let F (r : ∀ i, RosterRow x i) := c ⟨(rosterPoint r,p),epi_trans (rosterPoint_epi r) a⟩
  have hF : Measurable F :=
    hc.comp (((measurable_rosterPoint x).prodMk measurable_const).subtype_mk)
  let ex := rosterEnum (epi_refl x)
  let ey := rosterEnum (epi_trans b (epi_symm a))
  have hsx i : Surjective (ex i) := rosterEnum_surjective _ _
  have hsy i : Surjective (ey i) := rosterEnum_surjective _ _
  have ht : (fun i : Fin (n+1) => ex i.val (j i)) = (fun i : Fin (n+1) => ey i.val (l i)) :=
    funext fun i => rosterVal_injective (congrFun he i)
  change trace (F ∘ Pi.map ex) k j ↔ trace (F ∘ Pi.map ey) k l
  rw [trace_countable_chart ex hsx hF, trace_countable_chart ey hsy hF,ht]


end InvariantsUniversality.EPiTrace
end

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology

set_option linter.style.haveILetI false

namespace InvariantsUniversality.MarkedRoster

open JPCube (Cantor)
open CubeTrace (E0 E3 Grid)

abbrev Row := {a : ℕ → Cantor // Injective a}
abbrev Base := ℕ → Row

def eventuallyEqual {A : Type*} (x y : ℕ → A) : Prop :=
  ∃ n, ∀ k ≥ n, x k = y k

theorem eventuallyEqual_equivalence {A : Type*} : Equivalence (@eventuallyEqual A) := by
  refine ⟨fun x => ⟨0,fun _ _ => rfl⟩,?_ ,?_⟩
  · rintro x y ⟨n,h⟩
    exact ⟨n,fun k hk => (h k hk).symm⟩
  · rintro x y z ⟨n,h⟩ ⟨m,j⟩
    exact ⟨max n m,fun k hk => (h k ((le_max_left n m).trans hk)).trans
      (j k ((le_max_right n m).trans hk))⟩

theorem measurableSet_eventuallyEqual {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {xy : (ℕ → A) × (ℕ → A) | eventuallyEqual xy.1 xy.2} := by
  rw [show {xy : (ℕ → A) × (ℕ → A) | eventuallyEqual xy.1 xy.2} =
    ⋃ n : ℕ, ⋂ k ∈ {k : ℕ | n ≤ k}, {xy | xy.1 k = xy.2 k} by ext xy; simp [eventuallyEqual]]
  exact MeasurableSet.iUnion fun n => MeasurableSet.biInter (Set.to_countable _) fun k _ =>
    measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_snd)

theorem measurableSet_range_eq {P A : Type*} [MeasurableSpace P] [MeasurableSpace A]
    [MeasurableEq A] {x y : P → ℕ → A} (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {p | range (x p) = range (y p)} := by
  have h (f g : P → ℕ → A) (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {p | range (f p) ⊆ range (g p)} := by
    rw [show {p | range (f p) ⊆ range (g p)} =
        ⋂ i : ℕ, ⋃ j : ℕ, {p | g p j = f p i} by
      ext p
      simp [Set.range_subset_iff, Set.mem_range]]
    exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
      measurableSet_eq_fun ((measurable_pi_apply j).comp hg) ((measurable_pi_apply i).comp hf)
  rw [show {p | range (x p) = range (y p)} =
      {p | range (x p) ⊆ range (y p)} ∩ {p | range (y p) ⊆ range (x p)} by
    ext p
    exact ⟨fun hp => ⟨hp.le,hp.ge⟩,fun hp => Subset.antisymm hp.1 hp.2⟩]
  exact (h x y hx hy).inter (h y x hy hx)

theorem measurableSet_injective : MeasurableSet {a : ℕ → Cantor | Injective a} := by
  rw [show {a : ℕ → Cantor | Injective a} =
    ⋂ i : ℕ, ⋂ j ∈ {j : ℕ | i ≠ j}, {a : ℕ → Cantor | a i = a j}ᶜ by
    ext a
    simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
    exact ⟨fun h i j hne hij => hne (h hij),fun h i j hij => not_not.mp (fun hn => h i j hn hij)⟩]
  exact MeasurableSet.iInter fun i => MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

instance : StandardBorelSpace Row := measurableSet_injective.standardBorel

def R : Setoid Row where
  r a b := range a.val = range b.val ∧ eventuallyEqual a.val b.val
  iseqv := ⟨fun a => ⟨rfl,eventuallyEqual_equivalence.refl a.val⟩,
    fun h => ⟨h.1.symm,eventuallyEqual_equivalence.symm h.2⟩,
    fun h j => ⟨h.1.trans j.1,eventuallyEqual_equivalence.trans h.2 j.2⟩⟩

def stage (n : ℕ) : Setoid Row where
  r a b := range a.val = range b.val ∧ ∀ j ≥ n, a.val j = b.val j
  iseqv := ⟨fun _ => ⟨rfl,fun _ _ => rfl⟩,
    fun h => ⟨h.1.symm,fun j hj => (h.2 j hj).symm⟩,
    fun h t => ⟨h.1.trans t.1,fun j hj => (h.2 j hj).trans (t.2 j hj)⟩⟩

theorem row_hyperfinite : DJK.Hyperfinite R := by
  classical
  refine ⟨stage,fun a b h => Setoid.le_def.mpr (fun {x y} hxy => ⟨hxy.1,fun k hk => hxy.2 k (h.trans hk)⟩),
    ?_,?_,?_⟩
  · intro n
    rw [show {ab : Row × Row | stage n ab.1 ab.2} =
      {ab | range ab.1.val = range ab.2.val} ∩
      (⋂ k ∈ {k : ℕ | n ≤ k}, {ab | ab.1.val k = ab.2.val k}) by ext ab; simp; rfl]
    exact (measurableSet_range_eq (measurable_subtype_coe.comp measurable_fst)
      (measurable_subtype_coe.comp measurable_snd)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun k _ =>
        measurableSet_eq_fun ((measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_fst))
          ((measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)))
  · intro n a
    let S := {b | stage n a b}
    have hn (b : S) (i : Fin n) : ∃ j : Fin n, a.val j.val = b.val.val i.val := by
      have hj : b.val.val i.val ∈ range a.val := b.property.1.symm ▸ mem_range_self _
      obtain ⟨j,hj⟩ := hj
      have hlt : j < n := by
        by_contra hno
        have he : b.val.val j = b.val.val i.val :=
          (b.property.2 j (Nat.le_of_not_gt hno)).symm.trans hj
        exact hno (b.val.property he ▸ i.isLt)
      exact ⟨⟨j,hlt⟩,hj⟩
    let pref (b : S) (i : Fin n) : Fin n := (hn b i).choose
    have he (b : S) (i : Fin n) : a.val (pref b i).val = b.val.val i.val :=
      (hn b i).choose_spec
    have hi : Injective pref := by
      intro b c h
      apply Subtype.ext
      apply Subtype.ext
      funext k
      by_cases hk : k < n
      · let i : Fin n := ⟨k,hk⟩
        exact (he b i).symm.trans ((congrArg (fun l : Fin n => a.val l.val) (congrFun h i)).trans (he c i))
      · have hnk : n ≤ k := Nat.le_of_not_gt hk
        exact (b.property.2 k hnk).symm.trans (c.property.2 k hnk)
    have : Finite S := Finite.of_injective pref hi
    exact S.toFinite
  · intro a b
    exact ⟨fun h => let ⟨n,hn⟩ := h.2; ⟨n,h.1,hn⟩,
      fun ⟨n,hr,ht⟩ => ⟨hr,n,ht⟩⟩

theorem measurableSet_R : MeasurableSet {ab : Row × Row | R ab.1 ab.2} :=
  (measurableSet_range_eq (measurable_subtype_coe.comp measurable_fst)
    (measurable_subtype_coe.comp measurable_snd)).inter
    (measurableSet_eventuallyEqual.preimage
      ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)))

theorem row_comparison_exact (a b : Row) :
    R a b ↔ ∃ p : Equiv.Perm ℕ, {i | p i ≠ i}.Finite ∧ ∀ i, a.val (p i) = b.val i := by
  classical
  constructor
  · intro h
    have ha (i : ℕ) : b.val i ∈ range a.val := h.1.symm ▸ mem_range_self _
    have hb (i : ℕ) : a.val i ∈ range b.val := h.1 ▸ mem_range_self _
    choose p hp using ha
    choose q hq using hb
    let perm : Equiv.Perm ℕ := ⟨p,q,
      fun i => b.property ((hq (p i)).trans (hp i)),
      fun i => a.property ((hp (q i)).trans (hq i))⟩
    obtain ⟨N,hN⟩ := h.2
    refine ⟨perm,(Set.finite_lt_nat N).subset ?_,hp⟩
    intro i hi
    by_contra hn
    exact hi (a.property ((hp i).trans (hN i (Nat.le_of_not_gt hn)).symm))
  · rintro ⟨p,hp,h⟩
    constructor
    · ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨p.symm i, (h (p.symm i)).symm.trans (congrArg a.val (p.apply_symm_apply i))⟩
      · rintro ⟨i,rfl⟩
        exact ⟨p i,h i⟩
    · obtain ⟨N,hN⟩ := hp.bddAbove
      refine ⟨N+1,fun i hi => ?_⟩
      have he : p i = i := by
        by_contra hj
        have := hN (show i ∈ {j | p j ≠ j} from hj)
        omega
      simpa [he] using h i

def sameBase (a b : Base) : Prop := ∀ i, R (a i) (b i)

theorem sameBase_equivalence : Equivalence sameBase :=
  ⟨fun _ _ => R.iseqv.refl _,fun h i => R.iseqv.symm (h i),
    fun h j i => R.iseqv.trans (h i) (j i)⟩

theorem measurableSet_sameBase : MeasurableSet {ab : Base × Base | sameBase ab.1 ab.2} := by
  rw [show {ab : Base × Base | sameBase ab.1 ab.2} =
    ⋂ i : ℕ, {ab | R (ab.1 i) (ab.2 i)} by ext ab; simp [sameBase]]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable (fun ab : Base × Base => (ab.1 i,ab.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact measurableSet_R.preimage hm

def markedSet : Set (Base × Grid) := {p | ∀ i, p.2 i ∈ range (p.1 i).val}
abbrev Marked := {p // p ∈ markedSet}

theorem measurableSet_markedSet : MeasurableSet markedSet := by
  rw [show markedSet = ⋂ i : ℕ, ⋃ j : ℕ,
    {p : Base × Grid | (p.1 i).val j = p.2 i} by ext p; simp [markedSet]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
    measurableSet_eq_fun ((measurable_pi_apply j).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)))
       ((measurable_pi_apply i).comp measurable_snd)

instance : StandardBorelSpace Marked := measurableSet_markedSet.standardBorel

def T : Setoid Marked where
  r a b := sameBase a.val.1 b.val.1 ∧ eventuallyEqual a.val.2 b.val.2
  iseqv := ⟨fun _ => ⟨sameBase_equivalence.refl _, eventuallyEqual_equivalence.refl _⟩,
    fun h => ⟨sameBase_equivalence.symm h.1,eventuallyEqual_equivalence.symm h.2⟩,
    fun h j => ⟨sameBase_equivalence.trans h.1 j.1,eventuallyEqual_equivalence.trans h.2 j.2⟩⟩

theorem measurableSet_T : MeasurableSet {ab : Marked × Marked | T ab.1 ab.2} :=
  (measurableSet_sameBase.preimage
    ((measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)))).inter
  (measurableSet_eventuallyEqual.preimage
    ((measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd))))

theorem exists_embedding_base_to_EThree :
    ∃ q : Base → Grid, Measurable q ∧ Injective q ∧
      ∀ a b, sameBase a b ↔ E3 (q a) (q b) :=
  DJK.countable_product_reduces_EThree (fun _ => R) (fun _ => row_hyperfinite)

def graphBits (u : ℕ → ℕ) : Cantor :=
  fun k => decide (u (Nat.unpair k).1 = (Nat.unpair k).2)

theorem measurable_graphBits : Measurable graphBits := by
  refine measurable_pi_iff.mpr fun k => ?_
  exact (measurable_of_countable (fun j : ℕ => decide (j = (Nat.unpair k).2))).comp
    (measurable_pi_apply (Nat.unpair k).1)

theorem graphBits_exact (x y : ℕ → ℕ) : eventuallyEqual x y ↔ E0 (graphBits x) (graphBits y) := by
  rw [CubeTrace.e0_iff_eventual]
  constructor
  · rintro ⟨N,hN⟩
    let S : Set ℕ := (fun j => Nat.pair j (x j)) '' {j | j < N} ∪
      (fun j => Nat.pair j (y j)) '' {j | j < N}
    have hs : S.Finite := ((Set.finite_lt_nat N).image _).union ((Set.finite_lt_nat N).image _)
    obtain ⟨L,hL⟩ := hs.bddAbove
    refine ⟨L+1,fun k hk => ?_⟩
    have hnot : k ∉ S := fun hh => by have hh' := hL hh; omega
    let j := (Nat.unpair k).1
    let l := (Nat.unpair k).2
    have hp : Nat.pair j l = k := Nat.pair_unpair k
    by_cases h : N ≤ j
    · simp [graphBits,show (Nat.unpair k).1 = j from rfl,hN j h]
    · have hlt : j < N := Nat.lt_of_not_ge h
      have hx : x j ≠ l := by
        intro he
        exact hnot (Or.inl ⟨j,hlt,by change Nat.pair j (x j) = k; rw [he]; exact hp⟩)
      have hy : y j ≠ l := by
        intro he
        exact hnot (Or.inr ⟨j,hlt,by change Nat.pair j (y j) = k; rw [he]; exact hp⟩)
      change decide (x j = l) = decide (y j = l)
      simp [hx,hy]
  · rintro ⟨N,hN⟩
    refine ⟨N,fun j hj => ?_⟩
    have ht := hN (Nat.pair j (x j)) (hj.trans (Nat.left_le_pair _ _))
    have hxy : y j = x j := by
      simpa [graphBits,Nat.unpair_pair,eq_comm] using ht
    exact hxy.symm

abbrev WholeFiber (u : Base) := {p : Marked // sameBase p.val.1 u}

theorem indexExists {u : Base} (p : WholeFiber u) (i : ℕ) :
    ∃ j, (u i).val j = p.val.val.2 i := by
  have he := (p.property i).1
  change p.val.val.2 i ∈ range (u i).val
  rw [← he]
  exact p.val.property i

noncomputable def readIndices {u : Base} (p : WholeFiber u) : ℕ → ℕ := by
  classical
  exact fun i => Nat.find (indexExists p i)

theorem readIndices_spec {u : Base} (p : WholeFiber u) (i : ℕ) :
    (u i).val (readIndices p i) = p.val.val.2 i := by
  classical
  exact Nat.find_spec (indexExists p i)

theorem measurable_readIndices (u : Base) : Measurable (@readIndices u) := by
  classical
  refine measurable_pi_iff.mpr fun i => measurable_find (fun p => indexExists p i) fun j => ?_
  exact measurableSet_eq_fun measurable_const
    ((measurable_pi_apply i).comp (measurable_snd.comp
      (measurable_subtype_coe.comp measurable_subtype_coe)))

theorem fiber_iff_eventuallyEqual {u : Base} (p q : WholeFiber u) :
    T p.val q.val ↔ eventuallyEqual (readIndices p) (readIndices q) := by
  have hbase := sameBase_equivalence.trans p.property (sameBase_equivalence.symm q.property)
  have hi (i : ℕ) : p.val.val.2 i = q.val.val.2 i ↔ readIndices p i = readIndices q i := by
    rw [← readIndices_spec p i, ← readIndices_spec q i]
    exact (u i).property.eq_iff
  exact ⟨fun h => let ⟨N,hN⟩ := h.2; ⟨N,fun j hj => (hi j).mp (hN j hj)⟩,
    fun h => let ⟨N,hN⟩ := h; ⟨hbase,N,fun j hj => (hi j).mpr (hN j hj)⟩⟩

def atBase (u : Base) (z : ℕ → ℕ) : WholeFiber u :=
  ⟨⟨(u,fun i => (u i).val (z i)),fun i => mem_range_self (z i)⟩,sameBase_equivalence.refl u⟩

theorem measurable_atBase (u : Base) : Measurable (atBase u) :=
  ((measurable_const.prodMk (measurable_pi_iff.mpr (fun i =>
    (measurable_of_countable ((u i).val)).comp (measurable_pi_apply i)))).subtype_mk).subtype_mk

theorem readIndices_atBase (u : Base) (z : ℕ → ℕ) : readIndices (atBase u z) = z :=
  funext fun i => (u i).property (readIndices_spec (atBase u z) i)

def natOfBit (b : Bool) : ℕ := if b then 1 else 0

theorem natOfBit_injective : Injective natOfBit := by
  intro b c
  cases b <;> cases c <;> simp [natOfBit]

theorem fiber_degree_exact (u : Base) :
    (∃ r : WholeFiber u → Cantor, Measurable r ∧ ∀ p q, T p.val q.val ↔ E0 (r p) (r q)) ∧
    (∃ s : Cantor → WholeFiber u, Measurable s ∧ ∀ b c, E0 b c ↔ T (s b).val (s c).val) := by
  refine ⟨⟨graphBits ∘ readIndices,measurable_graphBits.comp (measurable_readIndices u),
    fun p q => (fiber_iff_eventuallyEqual p q).trans (graphBits_exact _ _)⟩,?_⟩
  let g (b : Cantor) (i : ℕ) := natOfBit (b i)
  refine ⟨atBase u ∘ g,(measurable_atBase u).comp
    (measurable_pi_iff.mpr fun i => (measurable_of_countable natOfBit).comp (measurable_pi_apply i)),?_⟩
  intro b c
  rw [CubeTrace.e0_iff_eventual]
  change _ ↔ T (atBase u (g b)).val (atBase u (g c)).val
  rw [fiber_iff_eventuallyEqual,readIndices_atBase,readIndices_atBase]
  exact exists_congr fun _ => forall_congr' fun _ => imp_congr_right fun _ => natOfBit_injective.eq_iff.symm

def graphSet (q : Base → Grid) : Set (Grid × Marked) :=
  {p | p.1 = q p.2.val.1}
abbrev Graph (q : Base → Grid) := {p // p ∈ graphSet q}

theorem measurableSet_graphSet {q : Base → Grid} (hq : Measurable q) : MeasurableSet (graphSet q) :=
  measurableSet_eq_fun measurable_fst
    (hq.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)))

def graphER (q : Base → Grid) : Setoid (Graph q) := Setoid.comap (fun p => p.val.2) T

theorem measurableSet_graphER (q : Base → Grid) :
    MeasurableSet {p : Graph q × Graph q | graphER q p.1 p.2} :=
  measurableSet_T.preimage
  ((measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
    (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)))

def intoGraph (q : Base → Grid) (a : Marked) : Graph q :=
  ⟨(q a.val.1,a),rfl⟩

theorem measurable_intoGraph {q : Base → Grid} (hq : Measurable q) : Measurable (intoGraph q) :=
  ((hq.comp (measurable_fst.comp measurable_subtype_coe)).prodMk measurable_id).subtype_mk

theorem graph_comparison_iff (q : Base → Grid) (a b : Marked) :
    graphER q (intoGraph q a) (intoGraph q b) ↔ T a b :=
  Iff.rfl

theorem graph_hom {q : Base → Grid} (hr : ∀ a b, sameBase a b ↔ E3 (q a) (q b)) :
    ∀ p r : Graph q, graphER q p r → E3 p.val.1 r.val.1 := by
  intro p r h
  have hp : p.val.1 = q p.val.2.val.1 := p.property
  have ht : r.val.1 = q r.val.2.val.1 := r.property
  rw [hp,ht]
  exact (hr _ _).mp h.1

abbrev GraphFiber (q : Base → Grid) (y : Grid) := {p : Graph q // E3 p.val.1 y}

theorem eThree_equivalence : Equivalence E3 := by
  have h : Equivalence E0 :=
    ⟨fun x => (CubeTrace.e0_iff_eventual x x).mpr (eventuallyEqual_equivalence.refl x),
      fun he => (CubeTrace.e0_iff_eventual ..).mpr
        (eventuallyEqual_equivalence.symm ((CubeTrace.e0_iff_eventual ..).mp he)),
      fun he hx => (CubeTrace.e0_iff_eventual ..).mpr
        (eventuallyEqual_equivalence.trans ((CubeTrace.e0_iff_eventual ..).mp he)
          ((CubeTrace.e0_iff_eventual ..).mp hx))⟩
  exact ⟨fun _ _ => h.refl _,fun he i => h.symm (he i),fun he ht i => h.trans (he i) (ht i)⟩

/-- The literal E₃ graph presentation has the full E₀ degree on
every nonempty whole inverse base-class fiber, not just on an equality slice. -/
theorem graph_fiber_degree_exact {q : Base → Grid} (hq : Measurable q)
    (hr : ∀ a b, sameBase a b ↔ E3 (q a) (q b)) (y : Grid) (hy : Nonempty (GraphFiber q y)) :
    (∃ r : GraphFiber q y → Cantor, Measurable r ∧
      ∀ p p', graphER q p.val p'.val ↔ E0 (r p) (r p')) ∧
    (∃ s : Cantor → GraphFiber q y, Measurable s ∧
      ∀ b b', E0 b b' ↔ graphER q (s b).val (s b').val) := by
  obtain ⟨p₀⟩ := hy
  let a₀ : Base := p₀.val.val.2.val.1
  have ha₀ : E3 (q a₀) y := (show p₀.val.val.1 = q a₀ from p₀.val.property) ▸ p₀.property
  let out (p : GraphFiber q y) : WholeFiber a₀ :=
    ⟨p.val.val.2,(hr _ _).mpr (eThree_equivalence.trans
      ((show p.val.val.1 = q p.val.val.2.val.1 from p.val.property) ▸ p.property)
      (eThree_equivalence.symm ha₀))⟩
  have ho : Measurable out :=
    (measurable_snd.comp (measurable_subtype_coe.comp measurable_subtype_coe)).subtype_mk
  let inc (p : WholeFiber a₀) : GraphFiber q y :=
    ⟨intoGraph q p.val,eThree_equivalence.trans ((hr _ _).mp p.property) ha₀⟩
  have hi : Measurable inc := ((measurable_intoGraph hq).comp measurable_subtype_coe).subtype_mk
  obtain ⟨⟨f,hf,hfR⟩,⟨g,hg,hgR⟩⟩ := fiber_degree_exact a₀
  exact ⟨⟨f ∘ out,hf.comp ho,fun p p' => hfR (out p) (out p')⟩,
    ⟨inc ∘ g,hi.comp hg,fun b c => hgR b c⟩⟩

/-- The constructive half of the printed sharp example: exact graph,
comparison, first-coordinate implication and every nonempty whole fiber.
The nonreducibility of its total relation is a separate missing theorem. -/
theorem marked_eThree_graph_hyperfinite_fibers :
    ∃ q : Base → Grid, Measurable q ∧ MeasurableSet (graphSet q) ∧
      MeasurableSet {p : Graph q × Graph q | graphER q p.1 p.2} ∧
      (∀ p r : Graph q, graphER q p r → E3 p.val.1 r.val.1) ∧
      (∀ y : Grid, Nonempty (GraphFiber q y) →
        (∃ r : GraphFiber q y → Cantor, Measurable r ∧
          ∀ p p', graphER q p.val p'.val ↔ E0 (r p) (r p')) ∧
        (∃ s : Cantor → GraphFiber q y, Measurable s ∧
          ∀ b b', E0 b b' ↔ graphER q (s b).val (s b').val)) := by
  obtain ⟨q,hq,_,hr⟩ := exists_embedding_base_to_EThree
  exact ⟨q,hq,measurableSet_graphSet hq,measurableSet_graphER q,graph_hom hr,
    fun y hy => graph_fiber_degree_exact hq hr y hy⟩

theorem isGδ_injective_row : IsGδ {a : ℕ → Cantor | Injective a} := by
  rw [show {a : ℕ → Cantor | Injective a} =
    ⋂ i : ℕ, ⋂ j ∈ {j : ℕ | i ≠ j}, {a : ℕ → Cantor | a i = a j}ᶜ by
    ext a
    simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
    exact ⟨fun h i j hne hij => hne (h hij),fun h i j hij => not_not.mp (fun hn => h i j hn hij)⟩]
  exact IsGδ.iInter fun i => IsGδ.biInter_of_isOpen (Set.to_countable _) fun j _ =>
    (isClosed_eq (continuous_apply i : Continuous (fun a : ℕ → Cantor => a i))
      (continuous_apply j)).isOpen_compl

abbrev RawBase := ℕ → ℕ → Cantor

def rawBaseGood : Set RawBase := {a | ∀ i, Injective (a i)}

theorem isGδ_rawBaseGood : IsGδ rawBaseGood := by
  rw [show rawBaseGood = ⋂ i : ℕ, (fun a : RawBase => a i) ⁻¹' {u | Injective u} by
    ext a; simp [rawBaseGood]]
  exact IsGδ.iInter fun i => isGδ_injective_row.preimage (continuous_apply i)

def baseHomeoRawGood : Base ≃ₜ rawBaseGood where
  toEquiv := {
    toFun := fun a => ⟨fun i => (a i).val,fun i => (a i).property⟩
    invFun := fun a i => ⟨a.val i,a.property i⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  continuous_toFun := (continuous_pi fun i => continuous_subtype_val.comp
    (continuous_apply i)).subtype_mk _
  continuous_invFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

/-- Gδ in Polish is Baire, by applying the dense Gδ result in the
Polish closure and then removing the redundant subtype. This follows the
closure argument in Mathlib's Apache-2.0 `Topology/Baire/LocallyCompactRegular`
for the locally compact case, but uses the existing Polish-closure theorem. -/
private theorem baire_of_Gδ_in_polish {C : Type*} [TopologicalSpace C] [PolishSpace C]
    {s : Set C} (hs : IsGδ s) : BaireSpace s := by
  have : PolishSpace (closure s) := isClosed_closure.polishSpace
  let u : Set (closure s) := Subtype.val ⁻¹' s
  have hu : IsGδ u := hs.preimage continuous_subtype_val
  have hd : Dense u := by simp [u,Subtype.dense_iff, inter_eq_right.mpr subset_closure]
  have : BaireSpace u := hu.baireSpace_of_dense hd
  let f : u ≃ₜ s := {
    toEquiv := {
      toFun := fun a => ⟨a.val.val,a.property⟩
      invFun := fun a => ⟨⟨a.val,subset_closure a.property⟩,a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  }
  exact f.baireSpace

theorem baire_base : BaireSpace Base := by
  letI : PolishSpace (ℕ → Bool) := PolishSpace.mk
  letI : PolishSpace (ℕ → ℕ → Bool) := PolishSpace.mk
  letI : PolishSpace RawBase := (PolishSpace.mk : PolishSpace (ℕ → ℕ → ℕ → Bool))
  have : BaireSpace rawBaseGood := baire_of_Gδ_in_polish isGδ_rawBaseGood
  exact baseHomeoRawGood.symm.baireSpace

def headMarked (a : Base) : Marked :=
  ⟨(a,fun i => (a i).val 0),fun _ => mem_range_self 0⟩

def rowPermHomeo (p : Equiv.Perm ℕ) : Row ≃ₜ Row where
  toEquiv := {
    toFun := fun a => ⟨a.val ∘ p,a.property.comp p.injective⟩
    invFun := fun a => ⟨a.val ∘ p.symm,a.property.comp p.symm.injective⟩
    left_inv := fun a => Subtype.ext (funext fun i => congrArg a.val (p.apply_symm_apply i))
    right_inv := fun a => Subtype.ext (funext fun i => congrArg a.val (p.symm_apply_apply i))
  }
  continuous_toFun := by
    have h : Continuous (fun a : Row => a.val ∘ p) := continuous_pi fun i =>
      (continuous_apply (p i)).comp continuous_subtype_val
    exact h.subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun a : Row => a.val ∘ p.symm) := continuous_pi fun i =>
      (continuous_apply (p.symm i)).comp continuous_subtype_val
    exact h.subtype_mk _

def headSwap (i : ℕ) : Base ≃ₜ Base :=
  Homeomorph.piCongrRight fun j =>
    if j = i then rowPermHomeo (Equiv.swap 0 1) else Homeomorph.refl Row

theorem headSwap_apply_ne (a : Base) {i j : ℕ} (h : j ≠ i) : headSwap i a j = a j := by
  simp [headSwap,h]

theorem headSwap_apply_eq (a : Base) (i : ℕ) :
    headSwap i a i = rowPermHomeo (Equiv.swap 0 1) (a i) := by
  simp [headSwap]

theorem headSwap_fixed_equivalence (a : Base) (i : ℕ) :
    T (headMarked a) (headMarked (headSwap i a)) := by
  constructor
  · intro j
    change R (a j) (headSwap i a j)
    by_cases h : j = i
    · subst j
      rw [headSwap_apply_eq]
      apply (row_comparison_exact _ _).mpr
      refine ⟨Equiv.swap 0 1,((Set.finite_singleton 1).insert 0).subset ?_,fun _ => rfl⟩
      intro j hj
      by_contra hnot
      apply hj
      exact Equiv.swap_apply_of_ne_of_ne (fun hx => hnot (Or.inl hx)) (fun hx => hnot (Or.inr hx))
    · rw [headSwap_apply_ne a h]
  · refine ⟨i+1,fun j hj => ?_⟩
    have hn : j ≠ i := by omega
    change (a j).val 0 = (headSwap i a j).val 0
    rw [headSwap_apply_ne a hn]

theorem headSwap_head_differs (a : Base) (i : ℕ) :
    (a i).val 0 ≠ (headSwap i a i).val 0 := by
  rw [headSwap_apply_eq]
  intro h
  change (a i).val 0 = (a i).val ((Equiv.swap 0 1) 0) at h
  have he := (a i).property h
  simp at he

/-- The final contradiction in the printed mr:fresh argument.
No invariant nonempty family of selected markers can be frozen outside
one finite row support on a genuinely nonmeager Baire-property set. -/
theorem no_positive_frozen_mark_thinning
    (D : Set Base) (s : Finset ℕ) (thin : Base → Set Grid)
    (hD : BaireMeasurableSet D) (hpos : ¬ IsMeagre D)
    (hne : ∀ a ∈ D, (thin a).Nonempty)
    (hinv : ∀ a ∈ D, ∀ b ∈ D, T (headMarked a) (headMarked b) → thin a = thin b)
    (hfix : ∀ a ∈ D, ∀ f ∈ thin a, ∀ i ∉ s, f i = (a i).val 0) : False := by
  have : BaireSpace Base := baire_base
  obtain ⟨U,hU,hDU⟩ := hD.residualEq_isOpen
  have hbad : IsMeagre {a | ¬ (a ∈ D ↔ a ∈ U)} := by
    dsimp [IsMeagre]
    filter_upwards [eventuallyEqSet_iff.mp hDU] with a ha
    exact fun h => h ha
  have hu : U.Nonempty := by
    by_contra hnone
    have he := Set.not_nonempty_iff_eq_empty.mp hnone
    apply hpos
    apply hbad.mono
    intro a ha hn
    simp [he,ha] at hn
  obtain ⟨a,ha⟩ := hu
  obtain ⟨I,W,hW,hIW⟩ := isOpen_pi_iff.mp hU a ha
  let V := (I : Set ℕ).pi W
  have hvOpen : IsOpen V := isOpen_set_pi I.finite_toSet (fun i hi => (hW i hi).1)
  have hvNe : V.Nonempty := ⟨a,fun i hi => (hW i hi).2⟩
  obtain ⟨j,hj⟩ := (I ∪ s).exists_notMem
  have hjI : j ∉ I := fun hh => hj (Finset.mem_union_left s hh)
  have hjs : j ∉ s := fun hh => hj (Finset.mem_union_right I hh)
  let S := headSwap j
  have hV (b : Base) (hb : b ∈ V) : S b ∈ V := by
    intro i hi
    have hiJ : i ≠ j := fun h => hjI (h ▸ hi)
    change headSwap j b i ∈ W i
    rw [headSwap_apply_ne b hiJ]
    exact hb i hi
  have hpull : IsMeagre (S ⁻¹' {a | ¬ (a ∈ D ↔ a ∈ U)}) :=
    (CubeTrace.isMeagre_homeo_preimage S _).mpr hbad
  obtain ⟨b,hb,hbv⟩ := (dense_of_mem_residual (hbad.union hpull)).exists_mem_open hvOpen hvNe
  have hbD : b ∈ D := by
    have hgood : b ∈ D ↔ b ∈ U := not_not.mp (fun hn => hb (Or.inl hn))
    exact hgood.mpr (hIW hbv)
  have hbSD : S b ∈ D := by
    have hgood : S b ∈ D ↔ S b ∈ U := not_not.mp (fun hn => hb (Or.inr hn))
    exact hgood.mpr (hIW (hV b hbv))
  have hm := hinv b hbD (S b) hbSD (headSwap_fixed_equivalence b j)
  obtain ⟨f,hf⟩ := hne b hbD
  exact headSwap_head_differs b j ((hfix b hbD f hf j hjs).symm.trans
    (hfix (S b) hbSD f (hm ▸ hf) j hjs))

open EPiToken (EPiDomain epi exists_reduction_to_epi_from_successor_lists)

private def rowIndex (n k : ℕ) : Fin (n+1) → ℕ :=
  (Encodable.decode k : Option (Fin (n+1) → ℕ)).getD (fun _ => 0)

private theorem rowIndex_surjective (n : ℕ) : Surjective (rowIndex n) :=
  fun w => ⟨Encodable.encode w,by simp [rowIndex]⟩

/-- The direct explicit-list version of Shani's countable-product
embedding (Example 4.3 and Theorem 4.15). -/
theorem countable_product_to_epi {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (F : ∀ i, Setoid (X i))
    (hB : ∀ i, MeasurableSet {xy : X i × X i | F i xy.1 xy.2})
    (hC : ∀ i x, {y | F i x y}.Countable) :
    ∃ f : (∀ i, X i) → EPiDomain EPiToken.Cantor, Measurable f ∧
      ∀ x y, (∀ i, F i (x i) (y i)) ↔ epi (f x) (f y) := by
  classical
  have he (i : ℕ) := LusinNovikov.exists_borel_class_enumerator_and_reanchor
    (F i) (F i).iseqv (hB i) (hC i)
  choose e re heM heS reM reV using he
  let E : Setoid (∀ i, X i) := {
    r x y := ∀ i, F i (x i) (y i)
    iseqv := ⟨fun _ _ => (F _).iseqv.refl _,fun h i => (F i).iseqv.symm (h i),
      fun h t i => (F i).iseqv.trans (h i) (t i)⟩
  }
  let Z (n : ℕ) := ∀ i : Fin (n+1), X i.val
  let cmp (n : ℕ) : Setoid (Z n) := {
    r x y := ∀ i, F i.val (x i) (y i)
    iseqv := ⟨fun _ _ => (F _).iseqv.refl _,fun h i => (F i.val).iseqv.symm (h i),
      fun h t i => (F i.val).iseqv.trans (h i) (t i)⟩
  }
  let tok (p : ∀ i, X i) (n : ℕ) : Z n := fun i => p i.val
  let dec (n : ℕ) (z : Z (n+1)) (k : ℕ) : Z n :=
    fun i => e i.val (rowIndex n k i) (z i.castSucc)
  have hdec (n : ℕ) (z : Z (n+1)) (t : Z n) :
      t ∈ range (dec n z) ↔ ∀ i, F i.val (z i.castSucc) (t i) := by
    constructor
    · rintro ⟨k,rfl⟩ i
      exact (heS _ _ _).mpr ⟨rowIndex n k i,rfl⟩
    · intro ht
      have hi (i : Fin (n+1)) := (heS _ _ _).mp (ht i)
      choose k hk using hi
      obtain ⟨m,rfl⟩ := rowIndex_surjective n k
      exact ⟨m,funext hk⟩
  exact exists_reduction_to_epi_from_successor_lists E {
    compare := cmp
    trueToken := tok
    trueMeasurable := fun _ => measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
    next := dec
    nextMeasurable := fun _ => measurable_pi_iff.mpr fun k =>
      measurable_pi_iff.mpr fun i => (heM i.val (_ : ℕ)).comp (measurable_pi_apply i.castSucc)
    complete := fun x y => ⟨fun hh _ i => hh i.val,fun hh i => hh i ⟨i,Nat.lt_succ_self _⟩⟩
    nextInvariant := fun n z v h => by
      ext t
      simp only [hdec]
      exact ⟨fun g i => (F i.val).iseqv.trans ((F i.val).iseqv.symm (h i.castSucc)) (g i),
        fun g i => (F i.val).iseqv.trans (h i.castSucc) (g i)⟩
    trueOccurs := fun n p => (hdec n _ _).mpr fun i => (F i.val).iseqv.refl _
    nextGuard := fun n p t h => (hdec n _ _).mp h
  }

theorem exists_reduction_eThree_to_epi :
    ∃ f : Grid → EPiDomain EPiToken.Cantor, Measurable f ∧
      ∀ x y, E3 x y ↔ epi (f x) (f y) := by
  let F : Setoid Cantor := ⟨eventuallyEqual,eventuallyEqual_equivalence⟩
  have hC (x : Cantor) : {y | F x y}.Countable := by
    obtain ⟨S,_,_,hS,hR⟩ := DJK.cubeTrace_eZero_hyperfinite
    have h : {y | F x y} = ⋃ n : ℕ, {y | S n x y} := by
      ext y
      simp only [mem_ofPred_eq,mem_iUnion]
      exact (CubeTrace.e0_iff_eventual x y).symm.trans
        (TauCeti.eZero_iff_finite.symm.trans (hR x y))
    rw [h]
    exact Set.countable_iUnion fun _ => (hS _ _).countable
  obtain ⟨r,hr,hR⟩ := countable_product_to_epi (X := fun _ => Cantor) (fun _ => F)
    (fun _ => measurableSet_eventuallyEqual) (fun _ => hC)
  exact ⟨r,hr,fun x y => (forall_congr' fun i => CubeTrace.e0_iff_eventual (x i) (y i)).trans (hR x y)⟩

def prependEThree (w : Grid × Cantor) : Grid
  | 0 => w.2
  | i+1 => w.1 i

theorem measurable_prependEThree : Measurable prependEThree := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i with
  | zero => exact measurable_snd
  | succ i => exact (measurable_pi_apply i).comp measurable_fst

theorem prependEThree_exact (x y : Grid × Cantor) :
    (E3 x.1 y.1 ∧ E0 x.2 y.2) ↔ E3 (prependEThree x) (prependEThree y) := by
  refine ⟨fun h i => ?_,fun h => ⟨fun i => h (i+1),h 0⟩⟩
  cases i with
  | zero => exact h.2
  | succ i => exact h.1 i

/-- Exactly the final nonreduction step of mr:kz-fibres, once the
independent marked fresh-head lemma has excluded T ≤_B EΠ. -/
theorem graph_not_product_of_marked_not_epi {q : Base → Grid} (hq : Measurable q)
    (hn : ¬ ∃ r : Marked → EPiDomain EPiToken.Cantor, Measurable r ∧
      ∀ a b, T a b ↔ epi (r a) (r b)) :
    ¬ ∃ g : Graph q → Grid × Cantor, Measurable g ∧
      ∀ a b, graphER q a b ↔ E3 (g a).1 (g b).1 ∧ E0 (g a).2 (g b).2 := by
  rintro ⟨g,hg,hG⟩
  obtain ⟨r,hr,hR⟩ := exists_reduction_eThree_to_epi
  let f (p : Marked) := r (prependEThree (g (intoGraph q p)))
  exact hn ⟨f,hr.comp (measurable_prependEThree.comp (hg.comp (measurable_intoGraph hq))),
    fun a b => (hG (intoGraph q a) (intoGraph q b)).trans
      ((prependEThree_exact _ _).trans (hR _ _))⟩

def HeadT : Setoid Base := Setoid.comap headMarked T

theorem measurable_headMarked : Measurable headMarked :=
  (measurable_id.prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (measurable_pi_apply i)))).subtype_mk

theorem measurable_headT : MeasurableSet {ab : Base × Base | HeadT ab.1 ab.2} :=
  measurableSet_T.preimage
    ((measurable_headMarked.comp measurable_fst).prodMk (measurable_headMarked.comp measurable_snd))

def field (a : Base) : Set Grid :=
  {g | (∀ i, g i ∈ range (a i).val) ∧ eventuallyEqual g (headMarked a).val.2}

theorem field_nonempty (a : Base) : (field a).Nonempty :=
  ⟨(headMarked a).val.2,(headMarked a).property,eventuallyEqual_equivalence.refl _⟩

theorem measurable_field : MeasurableSet {ab : Base × Grid | ab.2 ∈ field ab.1} := by
  change MeasurableSet {ab : Base × Grid | ab ∈ markedSet ∧ eventuallyEqual ab.2 (headMarked ab.1).val.2}
  exact measurableSet_markedSet.inter (measurableSet_eventuallyEqual.preimage
    (measurable_snd.prodMk (measurable_snd.comp (measurable_subtype_coe.comp
      (measurable_headMarked.comp measurable_fst)))))

theorem field_invariant {a b : Base} (h : HeadT a b) : field a = field b := by
  have he := h.1
  ext g
  constructor
  · intro hg
    exact ⟨fun i => (he i).1 ▸ hg.1 i,
      eventuallyEqual_equivalence.trans hg.2 h.2⟩
  · intro hg
    exact ⟨fun i => (he i).1.symm ▸ hg.1 i,
      eventuallyEqual_equivalence.trans hg.2 (eventuallyEqual_equivalence.symm h.2)⟩

def fieldList (a : Base) (n : ℕ) (w : Fin n → ℕ) : Grid :=
  fun j => if h : j < n then (a j).val (w ⟨j,h⟩) else (a j).val 0

theorem field_eq_explicit_lists (a : Base) :
    field a = ⋃ n : ℕ, range (fieldList a n) := by
  ext g
  constructor
  · rintro ⟨hm,N,hN⟩
    have h (j : Fin N) : ∃ k, (a j.val).val k = g j.val := hm j.val
    choose w hw using h
    refine mem_iUnion.mpr ⟨N,w,funext fun j => ?_⟩
    by_cases hj : j < N
    · simpa [fieldList,hj] using hw ⟨j,hj⟩
    · simpa [fieldList,hj,headMarked] using (hN j (Nat.le_of_not_gt hj)).symm
  · intro hg
    obtain ⟨N,w,rfl⟩ := mem_iUnion.mp hg
    refine ⟨fun j => ?_,N,fun j hj => ?_⟩
    · unfold fieldList
      split <;> exact mem_range_self _
    · have hlt : ¬ j < N := Nat.not_lt_of_ge hj
      simp [fieldList,hlt,headMarked]

theorem field_countable (a : Base) : (field a).Countable := by
  rw [field_eq_explicit_lists]
  exact Set.countable_iUnion fun _ => Set.countable_range _

theorem markIndex_exists (p : Marked) (i : ℕ) :
    ∃ k, (p.val.1 i).val k = p.val.2 i := p.property i

noncomputable def markIndex (p : Marked) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (markIndex_exists p i)

theorem markIndex_spec (p : Marked) (i : ℕ) :
    (p.val.1 i).val (markIndex p i) = p.val.2 i := by
  classical
  exact Nat.find_spec (markIndex_exists p i)

theorem markIndex_measurable (i : ℕ) : Measurable (fun p : Marked => markIndex p i) := by
  classical
  exact measurable_find (fun p => markIndex_exists p i) fun k =>
    measurableSet_eq_fun ((measurable_pi_apply k).comp (measurable_subtype_coe.comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_subtype_coe))))
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe))

noncomputable def moveMarkToHead (p : Marked) : Base :=
  fun i => rowPermHomeo (Equiv.swap 0 (markIndex p i)) (p.val.1 i)

theorem measurable_moveMarkToHead : Measurable moveMarkToHead := by
  refine measurable_pi_iff.mpr fun i => ?_
  let v (k : ℕ) (p : Marked) : Row := rowPermHomeo (Equiv.swap 0 k) (p.val.1 i)
  have hv (k : ℕ) : Measurable (v k) := by
    apply Measurable.subtype_mk
    exact measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply ((Equiv.swap 0 k) j)).comp (measurable_subtype_coe.comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_subtype_coe)))
  intro U hU
  rw [show (fun p : Marked => moveMarkToHead p i) ⁻¹' U =
    ⋃ k : ℕ, {p | markIndex p i = k} ∩ v k ⁻¹' U by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨markIndex p i,rfl,hp⟩
    · intro hp
      obtain ⟨k,hk,hp⟩ := mem_iUnion.mp hp
      change markIndex p i = k at hk
      change v (markIndex p i) p ∈ U
      rw [hk]
      exact hp]
  exact MeasurableSet.iUnion fun k => (markIndex_measurable i (measurableSet_singleton k)).inter (hv k hU)

theorem moveMarkToHead_is_equivalent (p : Marked) :
    T p (headMarked (moveMarkToHead p)) := by
  constructor
  · intro i
    apply (row_comparison_exact _ _).mpr
    let k := markIndex p i
    refine ⟨Equiv.swap 0 k,((Set.finite_singleton k).insert 0).subset ?_,fun _ => rfl⟩
    intro j hj
    by_contra hnot
    exact hj (Equiv.swap_apply_of_ne_of_ne (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h)))
  · refine ⟨0,fun i _ => ?_⟩
    change p.val.2 i = (p.val.1 i).val ((Equiv.swap 0 (markIndex p i)) 0)
    simpa using (markIndex_spec p i).symm

theorem moveMarkToHead_reduces (a b : Marked) :
    T a b ↔ HeadT (moveMarkToHead a) (moveMarkToHead b) :=
  ⟨fun h => T.iseqv.trans (T.iseqv.symm (moveMarkToHead_is_equivalent a))
      (T.iseqv.trans h (moveMarkToHead_is_equivalent b)),
    fun h => T.iseqv.trans (moveMarkToHead_is_equivalent a)
      (T.iseqv.trans h (T.iseqv.symm (moveMarkToHead_is_equivalent b)))⟩

end InvariantsUniversality.MarkedRoster


end


@[expose] public section

open Set Function Filter MeasureTheory Metric Topology TopologicalSpace
open scoped ENNReal

set_option linter.style.haveILetI false

namespace InvariantsUniversality.FreshHull

abbrev Word := List Bool
abbrev BallCode (X : Type*) := (Word → X) × (Word → ℝ)

noncomputable def shrink (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem shrink_pos (n : ℕ) : 0 < shrink n := pow_pos (by norm_num) _

def codeGood {X Y : Type*} [MetricSpace X] (f : X → Y) (y : Y) (w : BallCode X) : Prop :=
  ∀ l : Word, f (w.1 l) = y ∧ 0 < w.2 l ∧ w.2 l ≤ shrink l.length ∧
    (∀ a : Bool, w.2 (a::l) + dist (w.1 (a::l)) (w.1 l) ≤ w.2 l) ∧
    w.2 (false::l) + w.2 (true::l) < dist (w.1 (false::l)) (w.1 (true::l))

theorem exists_codeGood_of_perfect {X Y : Type*} [MetricSpace X] (f : X → Y) (y : Y)
    {D : Set X} (hD : Perfect D) (hn : D.Nonempty) (hsub : D ⊆ f ⁻¹' {y}) :
    ∃ w : BallCode X, codeGood f y w := by
  classical
  have step (n : ℕ) (p : D) (r : ℝ) (hr : 0 < r) :
      ∃ (q : D) (s : ℝ), 0 < s ∧ s ≤ shrink (n+1) ∧
         s + dist q.val p.val ≤ r ∧ s ≤ r ∧ 2 * s < dist p.val q.val := by
    obtain ⟨q,hq,hne⟩ := preperfect_iff_nhds.mp hD.acc p.val p.property
      (ball p.val (r/2)) (ball_mem_nhds _ (by positivity))
    have hd : 0 < dist p.val q := dist_pos.mpr (Ne.symm hne)
    have hclose := Metric.mem_ball.mp hq.1
    let s := min (shrink (n+1)) (min (r/4) (dist p.val q / 4))
    have s1 : s ≤ shrink (n+1) := min_le_left _ _
    have s2 : s ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    have s3 : s ≤ dist p.val q / 4 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨⟨q,hq.2⟩,s,lt_min (shrink_pos _) (lt_min (by positivity) (by positivity)),s1,?_,?_,?_⟩
    · change s + dist q p.val ≤ r
      linarith
    · linarith
    · change 2 * s < dist p.val q
      linarith
  let N (n : ℕ) := {z : D × ℝ // 0 < z.2 ∧ z.2 ≤ shrink n}
  let tr (n : ℕ) (p : N n) := step n p.val.1 p.val.2 p.property.1
  let child (n : ℕ) (p : N n) (b : Bool) : N (n+1) :=
    let q := (tr n p).choose
    let r := (tr n p).choose_spec.choose
    let hp := (tr n p).choose_spec.choose_spec
    ⟨(if b then q else p.val.1,r),hp.1,hp.2.1⟩
  have hstep (n : ℕ) (p : N n) (b : Bool) :
      (child n p b).val.2 + dist (child n p b).val.1.val p.val.1.val ≤ p.val.2 := by
    cases b
    · simpa [child] using (tr n p).choose_spec.choose_spec.2.2.2.1
    · simpa [child] using (tr n p).choose_spec.choose_spec.2.2.1
  have hsep (n : ℕ) (p : N n) :
      (child n p false).val.2 + (child n p true).val.2 <
        dist (child n p false).val.1.val (child n p true).val.1.val := by
    simpa [child,two_mul] using (tr n p).choose_spec.choose_spec.2.2.2.2
  let root : N 0 := ⟨(⟨hn.choose,hn.choose_spec⟩,1),by norm_num [shrink]⟩
  let t : (l : Word) → N l.length := List.rec root (fun b l v => child l.length v b)
  refine ⟨((fun l => (t l).val.1.val),(fun l => (t l).val.2)),?_⟩
  intro l
  refine ⟨hsub (t l).val.1.property,(t l).property.1,(t l).property.2,?_,?_⟩
  · intro b
    exact hstep l.length (t l) b
  · exact hsep l.length (t l)

theorem fiber_uncountable_of_codeGood {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) {y : Y} {w : BallCode X}
    (hw : codeGood f y w) : ¬ (f ⁻¹' {y}).Countable := by
  let D (l : Word) := closedBall (w.1 l) (w.2 l) ∩ f ⁻¹' {y}
  have hd (l : Word) : (D l).Nonempty :=
    ⟨w.1 l,mem_closedBall_self (hw l).2.1.le,(hw l).1⟩
  have hc (l : Word) : IsClosed (D l) :=
    isClosed_closedBall.inter (isClosed_singleton.preimage hf)
  have hanti : CantorScheme.Antitone D := by
    intro l a y hz
    exact ⟨closedBall_subset_closedBall' ((hw l).2.2.2.1 a) hz.1,hz.2⟩
  have hsep : CantorScheme.Disjoint D := by
    intro l a b hab
    have h : Disjoint (D (false::l)) (D (true::l)) :=
      (closedBall_disjoint_closedBall ((hw l).2.2.2.2)).mono inter_subset_left inter_subset_left
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact h
    · exact h.symm
    · exact (hab rfl).elim
  have hdiam (l : Word) : Metric.ediam (D l) ≤ ENNReal.ofReal (2 * shrink l.length) := by
    apply Metric.ediam_le_of_forall_dist_le
    intro u hu v hv
    have hu' := Metric.mem_closedBall.mp hu.1
    have hv' := Metric.mem_closedBall'.mp hv.1
    have ht := dist_triangle u (w.1 l) v
    have hr := (hw l).2.2.1
    linarith
  have hvan : CantorScheme.VanishingDiam D := by
    intro x
    have hpow : Tendsto shrink atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hupper : Tendsto (fun n => ENNReal.ofReal (2 * shrink n)) atTop (𝓝 0) := by
      have hh : Tendsto (fun n => 2 * shrink n) atTop (𝓝 (2 * 0)) := tendsto_const_nhds.mul hpow
      simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto _).comp hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => bot_le) fun n => ?_
    simpa only [PiNat.res_length] using hdiam (PiNat.res x n)
  have hfull := (hanti.closureAntitone hc).map_of_vanishingDiam hvan hd
  let inc (x : ℕ → Bool) : (CantorScheme.inducedMap D).1 :=
    ⟨x,hfull.symm ▸ mem_univ x⟩
  let g (x : ℕ → Bool) : f ⁻¹' {y} :=
    ⟨(CantorScheme.inducedMap D).2 (inc x),(CantorScheme.map_mem (inc x) 0).2⟩
  intro hcount
  have : Countable (f ⁻¹' {y}) := hcount.to_subtype
  have hi : Injective g := by
    intro x z hx
    have hs : (CantorScheme.inducedMap D).2 (inc x) = (CantorScheme.inducedMap D).2 (inc z) :=
      congrArg (fun u : f ⁻¹' {y} => u.val) hx
    exact congrArg Subtype.val (hsep.map_injective hs)
  exact CFWPlan.Route.PartA.not_countable_nat_bool (Injective.countable hi)

theorem measurableSet_codeGood {X Y : Type*} [MetricSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [MeasurableEq Y]
    {f : X → Y} (hf : Continuous f) :
    MeasurableSet {v : Y × BallCode X | codeGood f v.1 v.2} := by
  let S := Y × BallCode X
  let c (l : Word) (v : S) := v.2.1 l
  let r (l : Word) (v : S) := v.2.2 l
  let P (l : Word) : Set S := {v | f (c l v) = v.1}
  let Q (l : Word) : Set S := {v | 0 < r l v}
  let R (l : Word) : Set S := {v | r l v ≤ shrink l.length}
  let I (l : Word) (b : Bool) : Set S :=
    {v | r (b::l) v + dist (c (b::l) v) (c l v) ≤ r l v}
  let J (l : Word) : Set S := {v | r (false::l) v + r (true::l) v < dist (c (false::l) v) (c (true::l) v)}
  have hc (l : Word) : Measurable (c l) :=
    (measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)
  have hr (l : Word) : Measurable (r l) :=
    (measurable_pi_apply l).comp (measurable_snd.comp measurable_snd)
  rw [show {v : S | codeGood f v.1 v.2} =
    ⋂ l : Word, P l ∩ Q l ∩ R l ∩ (⋂ b, I l b) ∩ J l by
    ext v
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, P,Q,R,I,J]
    constructor
    · intro h l
      exact ⟨⟨⟨⟨(h l).1,(h l).2.1⟩,(h l).2.2.1⟩,(h l).2.2.2.1⟩,(h l).2.2.2.2⟩
    · intro h l
      exact ⟨(h l).1.1.1.1,(h l).1.1.1.2,(h l).1.1.2,(h l).1.2,(h l).2⟩]
  exact MeasurableSet.iInter fun l =>
    ((((measurableSet_eq_fun (hf.measurable.comp (hc l)) measurable_fst).inter
      (measurableSet_lt measurable_const (hr l))).inter
      (measurableSet_le (hr l) measurable_const)).inter
      (MeasurableSet.iInter fun b => measurableSet_le
        ((hr (b::l)).add ((hc (b::l)).dist (hc l))) (hr l))).inter
      (measurableSet_lt ((hr (false::l)).add (hr (true::l))) ((hc (false::l)).dist (hc (true::l))))

/-- Uncountability of a closed fiber is an analytic, not merely
a pointwise existence, test. Use a countable metric ball certificate;
no topology on the full continuous-function space is needed. -/
theorem analytic_uncountable_fibers_of_continuous {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : Continuous f) :
    AnalyticSet {y | ¬ (f ⁻¹' {y}).Countable} := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : PolishSpace X := inferInstance
  letI : StandardBorelSpace Y := inferInstance
  let S : Set (Y × BallCode X) := {v | codeGood f v.1 v.2}
  have hS : MeasurableSet S := measurableSet_codeGood hf
  have htest : {y | ¬ (f ⁻¹' {y}).Countable} = Prod.fst '' S := by
    ext y
    constructor
    · intro hn
      obtain ⟨P,hP,he,hsub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
        (isClosed_singleton.preimage hf) hn
      obtain ⟨v,hv⟩ := exists_codeGood_of_perfect f y hP he hsub
      exact ⟨(y,v),hv,rfl⟩
    · rintro ⟨⟨_,v⟩,hv,rfl⟩
      exact fiber_uncountable_of_codeGood hf hv
  rw [htest]
  exact hS.analyticSet_image measurable_fst

/-- The bad-base test for an arbitrary Borel graph, obtained by
putting its domain in a Polish topology in which the projection is
continuous, then using the explicit ball certificates. -/
theorem analytic_uncountable_sections {Y M : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace M] [StandardBorelSpace M]
    {G : Set (Y × M)} (hG : MeasurableSet G) :
    AnalyticSet {y | ¬ {m | (y,m) ∈ G}.Countable} := by
  let : StandardBorelSpace Y := inferInstance
  let : StandardBorelSpace G := hG.standardBorel
  let := upgradeStandardBorel G
  let f (x : G) := x.val.1
  have hf : Measurable f := measurable_fst.comp measurable_subtype_coe
  obtain ⟨t,_,hc,hp⟩ := Measurable.exists_continuous hf
  letI : TopologicalSpace G := t
  letI : PolishSpace G := hp
  let := upgradeIsCompletelyMetrizable G
  have ha := analytic_uncountable_fibers_of_continuous (f := f) hc
  convert ha using 1
  ext y
  apply not_congr
  let φ (p : f ⁻¹' {y}) := p.val.val.2
  have hi : Injective φ := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ h
    exact (show f p.val = y from p.property).trans (show f q.val = y from q.property).symm
  have hRange : range φ = {m | (y,m) ∈ G} := by
    ext m
    constructor
    · rintro ⟨p,rfl⟩
      have h : p.val.val.1 = y := p.property
      change (y,p.val.val.2) ∈ G
      exact Eq.mp (congrArg (fun z : Y × M => z ∈ G) (Prod.ext h rfl)) p.val.property
    · intro hm
      exact ⟨⟨⟨(y,m),hm⟩,rfl⟩,rfl⟩
  rw [← hRange]
  constructor
  · intro hc
    have : Countable (range φ) := hc.to_subtype
    have hi' : Injective (rangeFactorization φ) := fun _ _ h => hi (congrArg Subtype.val h)
    exact (Injective.countable hi').to_set
  · intro hc
    have : Countable (f ⁻¹' {y}) := hc.to_subtype
    exact Set.countable_range _

open HKLColoring (graphOf exists_invariant_borel_separator)

/-- Exact countable Borel invariant transport of a field carried by
a reduction. This avoids assuming a first-reflection or perfect-set
test as an axiom: the analytic bad-section test was proved above. -/
theorem exists_invariant_exact_countable_hull
    {P Y M : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace M] [StandardBorelSpace M]
    (E : Setoid P) (F : Setoid Y) (hF : MeasurableSet (graphOf F))
    {h : P → Y} (hh : Measurable h) (hr : ∀ p q, E p q ↔ F (h p) (h q))
    {Q : Set (P × M)} (hQ : MeasurableSet Q)
    (hcnt : ∀ p, {m | (p,m) ∈ Q}.Countable)
    (hQinv : ∀ p q, E p q → ∀ m, ((p,m) ∈ Q ↔ (q,m) ∈ Q)) :
    ∃ H : Set (Y × M), MeasurableSet H ∧ (∀ y, {m | (y,m) ∈ H}.Countable) ∧
      (∀ y z, F y z → ∀ m, ((y,m) ∈ H ↔ (z,m) ∈ H)) ∧
      ∀ p y, F (h p) y → ∀ m, ((y,m) ∈ H ↔ (p,m) ∈ Q) := by
  let := upgradeStandardBorel Y
  let := upgradeStandardBorel M
  let g (p : P × M) := (h p.1,p.2)
  have hg : Measurable g := (hh.comp measurable_fst).prodMk measurable_snd
  let S : Setoid (Y × M) := {
    r a b := F a.1 b.1 ∧ a.2 = b.2
    iseqv := ⟨fun _ => ⟨F.iseqv.refl _,rfl⟩,fun h => ⟨F.iseqv.symm h.1,h.2.symm⟩,
      fun h j => ⟨F.iseqv.trans h.1 j.1,h.2.trans j.2⟩⟩
  }
  have hSb : MeasurableSet (graphOf S) :=
    (hF.preimage ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))
  have hSa := hSb.analyticSet
  have haPlus := hQ.analyticSet_image hg
  have haMinus := hQ.compl.analyticSet_image hg
  have hsep : ∀ a ∈ g '' Q, ∀ b ∈ g '' Qᶜ, ¬ S a b := by
    rintro _ ⟨⟨p,m⟩,hp,rfl⟩ _ ⟨⟨q,n⟩,hn,rfl⟩ h
    obtain ⟨h₁,h₂⟩ := h
    change m = n at h₂
    subst n
    exact hn ((hQinv p q ((hr p q).mpr h₁) m).mp hp)
  obtain ⟨G,hplus,hminus,hGb,hGinv⟩ := exists_invariant_borel_separator hSa haPlus haMinus hsep
  have hGe (p : P) (y : Y) (he : F (h p) y) (m : M) :
      (y,m) ∈ G ↔ (p,m) ∈ Q := by
    constructor
    · intro hG
      by_contra hn
      have hp : (h p,m) ∈ G := hGinv (y,m) hG (h p,m) ⟨F.iseqv.symm he,rfl⟩
      exact Set.disjoint_left.mp hminus hp ⟨(p,m),hn,rfl⟩
    · intro hP
      exact hGinv (h p,m) (hplus ⟨(p,m),hP,rfl⟩) (y,m) ⟨he,rfl⟩
  let B : Set Y := {y | ¬ {m | (y,m) ∈ G}.Countable}
  have hBad : AnalyticSet B := analytic_uncountable_sections hGb
  have hRange : AnalyticSet (range h) := by
    rw [← image_univ]
    exact MeasurableSet.univ.analyticSet_image hh
  have hsep' : ∀ a ∈ range h, ∀ b ∈ B, ¬ F a b := by
    rintro _ ⟨p,rfl⟩ y hy h
    have he : {m | (y,m) ∈ G} = {m | (p,m) ∈ Q} := Set.ext (hGe p y h)
    exact hy (he.symm ▸ hcnt p)
  obtain ⟨A,hA,hAB,hAb,hAinv⟩ := exists_invariant_borel_separator hF.analyticSet hRange hBad hsep'
  refine ⟨G ∩ Prod.fst ⁻¹' A,hGb.inter (hAb.preimage measurable_fst),?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ A
    · have hgood : {m | (y,m) ∈ G}.Countable :=
        not_not.mp (fun hb => Set.disjoint_left.mp hAB hy hb)
      exact hgood.mono fun _ hm => hm.1
    · have hempty : {m | (y,m) ∈ G ∩ Prod.fst ⁻¹' A} = ∅ := by
        ext m
        change ((_ ∧ y ∈ A) ↔ _)
        simp [hy]
      rw [hempty]
      exact countable_empty
  · intro y z h m
    exact ⟨fun hc => ⟨hGinv (y,m) hc.1 (z,m) ⟨h,rfl⟩,hAinv y hc.2 z h⟩,
      fun hc => ⟨hGinv (z,m) hc.1 (y,m) ⟨F.iseqv.symm h,rfl⟩,hAinv z hc.2 y (F.iseqv.symm h)⟩⟩
  · intro p y hyrel m
    have hy : y ∈ A := hAinv (h p) (hA (mem_range_self p)) y hyrel
    exact ⟨fun hm => (hGe p y hyrel m).mp hm.1,fun hm => ⟨(hGe p y hyrel m).mpr hm,hy⟩⟩

open JPCube (Cantor)
open CubeTrace ChartTable

def dummy : Cantor := fun _ => false

def candidateEncode (a : Cantor) : Cantor
  | 0 => true
  | j+1 => a j

theorem candidateEncode_measurable : Measurable candidateEncode := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i with
  | zero => exact measurable_const
  | succ i => exact measurable_pi_apply i

theorem candidateEncode_injective : Injective candidateEncode := by
  intro a b h
  exact funext fun j => congrFun h (j+1)

theorem candidateEncode_ne_dummy (a : Cantor) : candidateEncode a ≠ dummy := by
  intro h
  exact Bool.noConfusion (congrFun h 0)

noncomputable def tagValue {M : Type*} (j : M → Cantor) (m : M) : Cantor :=
  candidateEncode (j m)

theorem tagValue_ne_dummy {M : Type*} (j : M → Cantor) (m : M) :
    tagValue j m ≠ dummy := candidateEncode_ne_dummy _

theorem total_enum_with_dummy {Y M : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace M] [StandardBorelSpace M] {H : Set (Y × M)} (hH : MeasurableSet H)
    (hc : ∀ y, {m | (y,m) ∈ H}.Countable) :
    ∃ (j : M → Cantor) (e : ℕ → Y → Cantor), Measurable j ∧ Injective j ∧
      (∀ k, Measurable (e k)) ∧ ∀ y, range (fun k => e k y) =
        insert dummy (tagValue j '' {m | (y,m) ∈ H}) := by
  obtain ⟨j,hj,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated M
  let g (a : Y × M) := (a.1,tagValue j a.2)
  have hf : MeasurableEmbedding (tagValue j) :=
    (candidateEncode_measurable.comp hj).measurableEmbedding (candidateEncode_injective.comp hi)
  have hg : MeasurableEmbedding g := MeasurableEmbedding.id.prodMap hf
  let A : Set (Y × Cantor) := g '' H ∪ {a | a.2 = dummy}
  have hAb : MeasurableSet A :=
    (hg.measurableSet_image.mpr hH).union (measurable_snd (measurableSet_singleton dummy))
  have hSect (y : Y) : {a | (y,a) ∈ A} =
      insert dummy (tagValue j '' {m | (y,m) ∈ H}) := by
    ext a
    constructor
    · rintro (⟨⟨z,m⟩,hm,he⟩ | hh)
      · have hz : z = y := congrArg Prod.fst he
        have hm' : tagValue j m = a := congrArg Prod.snd he
        exact Or.inr ⟨m,hz ▸ hm,hm'⟩
      · exact Or.inl hh
    · intro h
      rcases h with rfl | ⟨m,hm,rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨(y,m),hm,rfl⟩
  have hc' (y : Y) : {a | (y,a) ∈ A}.Countable := by
    rw [hSect]
    exact ((hc y).image _).insert _
  have hn (y : Y) : ∃ a, (y,a) ∈ A := ⟨dummy,Or.inr rfl⟩
  obtain ⟨e,he,hEq⟩ := LusinNovikov.exists_total_borel_enumerator hAb hc' hn
  refine ⟨j,e,hj,hi,he,fun y => ?_⟩
  rw [← hSect]
  exact Set.ext fun a => (hEq y a).symm

abbrev Baire := ℕ → ℕ
abbrev Prefix (n : ℕ) := Fin n → ℕ

def isCaptured (F : Baire → Cantor) {n : ℕ} (t : Prefix n) (v : Cantor) : Prop :=
  IsMeagre ({z | F z ≠ v} ∩ actualCylinder t)

noncomputable def constGuess (F : Baire → Cantor) {n : ℕ} (t : Prefix n) : Cantor :=
  fun k => Bool.not (traceBit (fun z l => Bool.not (F z l)) k t)

noncomputable def capture (F : Baire → Cantor) {n : ℕ} (t : Prefix n) : Cantor := by
  classical
  exact if isCaptured F t (constGuess F t) then constGuess F t else dummy

theorem cylinder_nonmeagre {n : ℕ} (t : Prefix n) : ¬ IsMeagre (actualCylinder (X := fun _ => ℕ) t) := by
  classical
  let z (k : ℕ) : ℕ := if h : k < n then t ⟨k,h⟩ else 0
  have hz : z ∈ actualCylinder (X := fun _ => ℕ) t := by
    intro k
    simp [z,k.isLt]
  intro h
  obtain ⟨x,hx,hxd⟩ := (dense_of_mem_residual h).exists_mem_open (isOpen_actualCylinder (X := fun _ => ℕ) t) ⟨z,hz⟩
  exact hx hxd

theorem isCaptured_unique {F : Baire → Cantor} {n : ℕ} {t : Prefix n}
    {v w : Cantor} (hv : isCaptured F t v) (hw : isCaptured F t w) : v = w := by
  by_contra h
  apply cylinder_nonmeagre t
  apply (hv.union hw).mono
  intro z hz
  by_cases hv' : F z = v
  · exact Or.inr ⟨fun j => h (hv'.symm.trans j),hz⟩
  · exact Or.inl ⟨hv',hz⟩

theorem constGuess_eq_of_isCaptured {F : Baire → Cantor} {n : ℕ} {t : Prefix n}
    {v : Cantor} (hv : isCaptured F t v) : constGuess F t = v := by
  classical
  funext k
  cases hk : v k with
  | true =>
    have hm : IsMeagre ({z | Bool.not (F z k) = true} ∩ actualCylinder t) :=
      hv.mono (by rintro z ⟨hz,ht⟩; exact ⟨fun he => by simp [he,hk] at hz,ht⟩)
    simpa [constGuess,traceBit,trace,hk] using hm
  | false =>
    have hm : ¬ IsMeagre ({z | Bool.not (F z k) = true} ∩ actualCylinder t) := by
      intro hZ
      exact cylinder_nonmeagre t ((hv.union hZ).mono (by
        intro z hz
        by_cases he : F z = v
        · exact Or.inr ⟨by simp [he,hk],hz⟩
        · exact Or.inl ⟨he,hz⟩))
    simpa [constGuess,traceBit,trace,hk] using hm

theorem capture_eq_iff {F : Baire → Cantor} {n : ℕ} {t : Prefix n}
    {v : Cantor} (hnd : v ≠ dummy) : capture F t = v ↔ isCaptured F t v := by
  classical
  constructor
  · intro he
    by_cases h : isCaptured F t (constGuess F t)
    · simp [capture,h] at he
      exact he ▸ h
    · exact (hnd (by simpa [capture,h] using he.symm)).elim
  · intro h
    have he := constGuess_eq_of_isCaptured h
    have hc : isCaptured F t (constGuess F t) := he.symm ▸ h
    simpa [capture,hc] using he

theorem measurable_constGuess {P : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    {F : P × Baire → Cantor} (hf : Measurable F) {n : ℕ} (t : Prefix n) :
    Measurable (fun p => constGuess (fun z => F (p,z)) t) := by
  have hm : Measurable (fun x : P × Baire => fun k => Bool.not (F x k)) :=
    measurable_pi_iff.mpr fun k =>
      (measurable_of_countable Bool.not).comp ((measurable_pi_apply k).comp hf)
  exact measurable_pi_iff.mpr fun k => (measurable_of_countable Bool.not).comp
    (measurable_traceBit hm k t)

theorem measurable_capture {P : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    {F : P × Baire → Cantor} (hf : Measurable F) {n : ℕ} (t : Prefix n) :
    Measurable (fun p => capture (fun z => F (p,z)) t) := by
  classical
  let G (p : P) := constGuess (fun z => F (p,z)) t
  have hg : Measurable G := measurable_constGuess hf t
  let test (x : P × Baire) : Cantor := fun _ => if F x = G x.1 then false else true
  have hm : Measurable test := measurable_pi_iff.mpr fun _ =>
    Measurable.ite (measurableSet_eq_fun hf (hg.comp measurable_fst)) measurable_const measurable_const
  have ht := measurable_traceBit hm 0 t
  have he : {p | isCaptured (fun z => F (p,z)) t (G p)} =
      {p | traceBit (fun z => test (p,z)) 0 t = false} := by
    ext p
    simp [traceBit,trace,isCaptured,test]
  have hgood : MeasurableSet {p | isCaptured (fun z => F (p,z)) t (G p)} :=
    he.symm ▸ ht (measurableSet_singleton false)
  exact Measurable.ite hgood hg measurable_const

theorem exists_captured_cell {F : ℕ → Baire → Cantor} (hf : ∀ k, Measurable (F k))
    {v : Cantor} (hv : ∀ z, ∃ k, F k z = v) :
    ∃ (n k : ℕ) (t : Prefix (n+1)), isCaptured (F k) t v := by
  classical
  have hn : ¬ IsMeagre (univ : Set Baire) := by
    have hu : (actualCylinder (X := fun _ => ℕ) (fun i : Fin 0 => i.elim0)) = univ := by
      ext z
      simp [actualCylinder]
    rw [← hu]
    exact cylinder_nonmeagre _
  have hk : ∃ k, ¬ IsMeagre {z | F k z = v} := by
    by_contra h
    apply hn
    apply (isMeagre_iUnion (fun k => not_not.mp (fun hm => h ⟨k,hm⟩))).mono
    intro z _
    exact mem_iUnion.mpr (hv z)
  obtain ⟨k,hk⟩ := hk
  have hEq : MeasurableSet {z | F k z = v} := measurableSet_eq_fun (hf k) measurable_const
  obtain ⟨O,hO,hB⟩ := hEq.residualEq_isOpen
  have hbad : IsMeagre {z | ¬ (F k z = v ↔ z ∈ O)} := by
    dsimp [IsMeagre]
    filter_upwards [eventuallyEqSet_iff.mp hB] with z hz
    exact fun he => he hz
  have hne : O.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    apply hk
    apply hbad.mono
    intro z hz he'
    have hh : F k z = v ↔ z ∈ O := he'
    have hh' : F k z = v := hz
    simpa [he] using hh.mp hh'
  obtain ⟨z,hz⟩ := hne
  obtain ⟨I,W,hW,hIW⟩ := isOpen_pi_iff.mp hO z hz
  obtain ⟨N,hN⟩ := I.bddAbove
  let t : Prefix (N+1) := fun i => z i.val
  have hsub : actualCylinder (X := fun _ => ℕ) t ⊆ O := by
    intro a ha
    apply hIW
    intro i hi
    have hi' : i < N+1 := Nat.lt_succ_of_le (hN hi)
    have hf : a i = z i := ha ⟨i,hi'⟩
    exact hf.symm ▸ (hW i hi).2
  refine ⟨N,k,t,hbad.mono ?_⟩
  intro a ha he
  exact ha.1 (he.mpr (hsub ha.2))

open EPiToken (EPiDomain epi)
open EPiTrace (chart chart_epi rawPrefix evalTuple epi_refl epi_symm epi_trans)

section ActualLookup

variable {B : Type*} [MeasurableSpace B]

noncomputable def epiValueCapture (e : ℕ → EPiDomain B → Cantor) (x : EPiDomain B)
    {n : ℕ} (k : ℕ) (j : EPiTrace.Ind n) : Cantor :=
  capture (e k ∘ chart x) j

theorem measurable_epiValueCapture {P : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    {e : ℕ → EPiDomain B → Cantor} (he : ∀ k, Measurable (e k))
    {h : P → EPiDomain B} (hh : Measurable h) {n : ℕ} (k : ℕ) (j : EPiTrace.Ind n) :
    Measurable (fun p => epiValueCapture e (h p) k j) :=
  measurable_capture ((he k).comp (EPiTrace.measurable_chart hh)) j

theorem epi_isCaptured_transport {P : Type*} [MeasurableSpace P] {h : P → EPiDomain B}
    {e : ℕ → EPiDomain B → Cantor} (he : ∀ k, Measurable (e k))
    (p : P) {x y : EPiDomain B} (a : epi x (h p)) (b : epi y (h p))
    (n k : ℕ) {j l : EPiTrace.Ind n} {v : Cantor}
    (hm : evalTuple (rawPrefix x.val n) j = evalTuple (rawPrefix y.val n) l) :
    isCaptured (e k ∘ chart x) j v ↔ isCaptured (e k ∘ chart y) l v := by
  classical
  let F (w : EPiTrace.Compatible h) : Cantor := fun _ =>
    if e k w.val.1 = v then false else true
  have hf : Measurable F := measurable_pi_iff.mpr fun _ =>
    Measurable.ite (measurableSet_eq_fun ((he k).comp
      (measurable_fst.comp measurable_subtype_coe)) measurable_const) measurable_const measurable_const
  have hyp := EPiTrace.trace_anchored_transport hf p a b n 0 hm
  have he (u : EPiDomain B) (hu : epi u (h p)) :
      F ∘ EPiTrace.anchoredChart p u hu =
        (fun z : Baire => fun _ : ℕ => decide (e k (chart u z) ≠ v)) := by
    funext z l
    change (if e k (chart u z) = v then false else true) = decide (e k (chart u z) ≠ v)
    by_cases h0 : e k (chart u z) = v <;> simp [h0]
  rw [he x a, he y b] at hyp
  exact not_iff_not.mp (by simpa [trace,isCaptured] using hyp)

theorem epi_capture_eq_transport {P : Type*} [MeasurableSpace P] {h : P → EPiDomain B}
    {e : ℕ → EPiDomain B → Cantor} (he : ∀ k, Measurable (e k))
    (p : P) {x y : EPiDomain B} (a : epi x (h p)) (b : epi y (h p))
    (n k : ℕ) {j l : EPiTrace.Ind n}
    (hm : evalTuple (rawPrefix x.val n) j = evalTuple (rawPrefix y.val n) l) :
    epiValueCapture e x k j = epiValueCapture e y k l := by
  let A := epiValueCapture e x k j
  let Bv := epiValueCapture e y k l
  change A = Bv
  by_cases hA : A = dummy
  · by_contra hB
    have hB' : Bv ≠ dummy := fun hn => hB (hA.trans hn.symm)
    have ht : A = Bv := (capture_eq_iff hB').mpr
      ((epi_isCaptured_transport he p a b n k hm).mpr ((capture_eq_iff hB').mp rfl))
    exact hB ht
  · exact ((capture_eq_iff hA).mpr
      ((epi_isCaptured_transport he p a b n k hm).mp ((capture_eq_iff hA).mp rfl))).symm

def tableIndex (n k : ℕ) : EPiTrace.Ind n :=
  (Encodable.decode k : Option (EPiTrace.Ind n)).getD (fun _ => 0)

private theorem tableIndex_surjective (n : ℕ) : Surjective (tableIndex n) :=
  fun t => ⟨Encodable.encode t,by simp [tableIndex]⟩

noncomputable def epiTable (e : ℕ → EPiDomain B → Cantor)
    (x : EPiDomain B) (n : ℕ) (k : ℕ) : Cantor :=
  epiValueCapture e x (Nat.unpair k).1 (tableIndex n (Nat.unpair k).2)

omit [MeasurableSpace B] in
theorem epiTable_range {e : ℕ → EPiDomain B → Cantor}
    (x : EPiDomain B) (n : ℕ) (v : Cantor) :
    v ∈ range (epiTable e x n) ↔ ∃ k j, epiValueCapture (n := n) e x k j = v := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,_,rfl⟩
  · rintro ⟨k,j,h⟩
    obtain ⟨l,rfl⟩ := tableIndex_surjective n j
    exact ⟨Nat.pair k l,by simpa [epiTable,Nat.unpair_pair] using h⟩

theorem epiTable_range_transport {P : Type*} [MeasurableSpace P] {h : P → EPiDomain B}
    {e : ℕ → EPiDomain B → Cantor} (he : ∀ k, Measurable (e k))
    (p : P) {x y : EPiDomain B} (a : epi x (h p)) (b : epi y (h p)) (n : ℕ) :
    range (epiTable e x n) = range (epiTable e y n) := by
  have hx : epi x y := epi_trans a (epi_symm b)
  ext v
  rw [epiTable_range,epiTable_range]
  constructor
  · rintro ⟨k,j,rfl⟩
    obtain ⟨l,hl⟩ := EPiTrace.exists_matching_indices hx j
    exact ⟨k,l,(epi_capture_eq_transport he p a b n k hl).symm⟩
  · rintro ⟨k,j,rfl⟩
    obtain ⟨l,hl⟩ := EPiTrace.exists_matching_indices (epi_symm hx) j
    exact ⟨k,l,epi_capture_eq_transport he p a b n k hl.symm⟩

theorem epiTable_eq_of_prefix {P : Type*} [MeasurableSpace P] {h : P → EPiDomain B}
    {e : ℕ → EPiDomain B → Cantor} (he : ∀ k, Measurable (e k))
    (p : P) {x y : EPiDomain B} (a : epi x (h p)) (b : epi y (h p)) {n : ℕ}
    (hp : rawPrefix x.val n = rawPrefix y.val n) :
    epiTable e x n = epiTable e y n := by
  funext k
  have hm := congrArg (fun r => evalTuple r (tableIndex n (Nat.unpair k).2)) hp
  exact epi_capture_eq_transport he p a b n (Nat.unpair k).1 hm


structure LookupData {P M : Type*} [MeasurableSpace P] [MeasurableSpace M]
    (E : Setoid P) (h : P → EPiDomain B) (Q : Set (P × M)) where
  tag : M → Cantor
  en : ℕ → EPiDomain B → Cantor
  tagMeas : Measurable tag
  tagInj : Injective tag
  enMeas : ∀ k, Measurable (en k)
  listed : ∀ p y, epi y (h p) →
    range (fun k => en k y) = insert dummy (tagValue tag '' {m | (p,m) ∈ Q})
  pBase : Measurable h
  pRed : ∀ p q, E p q ↔ epi (h p) (h q)
  pNe : ∀ p, ∃ m, (p,m) ∈ Q

namespace LookupData

variable {P M : Type*} [MeasurableSpace P] [MeasurableSpace M]
  {E : Setoid P} {h : P → EPiDomain B} {Q : Set (P × M)}

theorem rank_exists (s : LookupData E h Q) (p : P) :
    ∃ n k, epiTable s.en (h p) n k ≠ dummy := by
  obtain ⟨m,hm⟩ := s.pNe p
  let A (k : ℕ) := s.en k ∘ chart (h p)
  have hM (k : ℕ) : Measurable (A k) := (s.enMeas k).comp
    ((EPiTrace.measurable_chart (measurable_const : Measurable (fun _ : P => h p))).comp
      (show Measurable (fun z : Baire => (p,z)) from measurable_const.prodMk measurable_id))
  have hV (z : Baire) : ∃ k, A k z = tagValue s.tag m := by
    have ht : tagValue s.tag m ∈ range (fun k => s.en k (chart (h p) z)) :=
      (s.listed p _ (chart_epi (h p) z)).symm ▸ Or.inr ⟨m,hm,rfl⟩
    exact ht
  obtain ⟨n,k,t,ht⟩ := exists_captured_cell hM hV
  have ht' : epiValueCapture s.en (h p) k t = tagValue s.tag m :=
    (capture_eq_iff (tagValue_ne_dummy s.tag m)).mpr ht
  obtain ⟨l,hl⟩ := (epiTable_range (h p) n _).mpr ⟨k,t,ht'⟩
  exact ⟨n,l,hl.trans_ne (tagValue_ne_dummy s.tag m)⟩

noncomputable def rank (s : LookupData E h Q) (p : P) : ℕ := by
  classical
  exact Nat.find (s.rank_exists p)

noncomputable def out (s : LookupData E h Q) (p : P) : ℕ → Cantor :=
  epiTable s.en (h p) (s.rank p)

theorem rank_spec (s : LookupData E h Q) (p : P) : ∃ k, s.out p k ≠ dummy := by
  classical
  exact Nat.find_spec (s.rank_exists p)

theorem rank_eq (s : LookupData E h Q) {p q : P} (hep : E p q) : s.rank p = s.rank q := by
  classical
  have heq (n : ℕ) : range (epiTable s.en (h p) n) = range (epiTable s.en (h q) n) :=
    epiTable_range_transport s.enMeas p (epi_refl _) (epi_symm ((s.pRed p q).mp hep)) n
  have ht (n : ℕ) : (∃ k, epiTable s.en (h p) n k ≠ dummy) ↔ ∃ k, epiTable s.en (h q) n k ≠ dummy := by
    rw [show (∃ k, epiTable s.en (h p) n k ≠ dummy) ↔
      ∃ a ∈ range (epiTable s.en (h p) n), a ≠ dummy by
        exact ⟨fun ⟨k,h⟩ => ⟨_,⟨k,rfl⟩,h⟩,fun ⟨_,⟨k,rfl⟩,h⟩ => ⟨k,h⟩⟩,heq]
    exact ⟨fun ⟨_,⟨k,rfl⟩,h⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨_,⟨k,rfl⟩,h⟩⟩
  exact le_antisymm (Nat.find_min' (s.rank_exists p) ((ht _).mpr (s.rank_spec q)))
    (Nat.find_min' (s.rank_exists q) ((ht _).mp (s.rank_spec p)))

theorem measurable_table (s : LookupData E h Q) [StandardBorelSpace P] (n k : ℕ) :
    Measurable (fun p => epiTable s.en (h p) n k) :=
  measurable_epiValueCapture s.enMeas s.pBase _ _

theorem measurable_rank (s : LookupData E h Q) [StandardBorelSpace P] : Measurable s.rank := by
  classical
  refine measurable_find s.rank_exists fun n => ?_
  rw [show {p | ∃ k, epiTable s.en (h p) n k ≠ dummy} =
    ⋃ k : ℕ, {p | epiTable s.en (h p) n k = dummy}ᶜ by ext; simp]
  exact MeasurableSet.iUnion fun k => ((s.measurable_table n k) (measurableSet_singleton dummy)).compl

theorem measurable_nat_mix {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    {g : ℕ → X → A} (hg : ∀ n, Measurable (g n)) {k : X → ℕ} (hk : Measurable k) :
    Measurable (fun p => g (k p) p) := by
  intro U hU
  rw [show (fun p => g (k p) p) ⁻¹' U = ⋃ n : ℕ, {p | k p = n} ∩ g n ⁻¹' U by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨k p,rfl,hp⟩
    · intro hp
      obtain ⟨n,hn,hp⟩ := mem_iUnion.mp hp
      change k p = n at hn
      change g (k p) p ∈ U
      rw [hn]
      exact hp]
  exact MeasurableSet.iUnion fun n => (hk (measurableSet_singleton n)).inter (hg n hU)

theorem measurable_out (s : LookupData E h Q) [StandardBorelSpace P] : Measurable s.out :=
  measurable_pi_iff.mpr fun k => measurable_nat_mix
    (fun n => s.measurable_table n k) s.measurable_rank

theorem in_field (s : LookupData E h Q) (p : P) (v : Cantor)
    (hv : v ≠ dummy) (hv' : v ∈ range (s.out p)) :
    ∃ m, (p,m) ∈ Q ∧ tagValue s.tag m = v := by
  obtain ⟨k,t,ht⟩ := (epiTable_range (h p) (s.rank p) v).mp hv'
  have hCap : isCaptured (s.en k ∘ chart (h p)) t v := (capture_eq_iff hv).mp ht
  let z (i : ℕ) := if hi : i < s.rank p + 1 then t ⟨i,hi⟩ else 0
  have hz : z ∈ actualCylinder (X := fun _ => ℕ) t := by
    intro i
    simp only [z,dite_eq_left i.isLt]
  obtain ⟨z',hg,hzt⟩ := (dense_of_mem_residual hCap).exists_mem_open
    (isOpen_actualCylinder (X := fun _ => ℕ) t) ⟨z,hz⟩
  have heq : s.en k (chart (h p) z') = v := not_not.mp (fun hn => hg ⟨hn,hzt⟩)
  have hv'' : v ∈ range (fun k' => s.en k' (chart (h p) z')) := ⟨k,heq⟩
  rw [s.listed p _ (chart_epi _ _)] at hv''
  rcases hv'' with hfalse | ⟨m,hm,heq'⟩
  · exact (hv hfalse).elim
  · exact ⟨m,hm,heq'⟩

theorem out_nonempty (s : LookupData E h Q) (p : P) :
    ∃ m, tagValue s.tag m ∈ range (s.out p) := by
  obtain ⟨k,hk⟩ := s.rank_spec p
  obtain ⟨m,_,hm⟩ := s.in_field p (s.out p k) hk ⟨k,rfl⟩
  exact ⟨m,k,hm.symm⟩

theorem out_sub (s : LookupData E h Q) (p : P) (m : M)
    (hm : tagValue s.tag m ∈ range (s.out p)) : (p,m) ∈ Q := by
  obtain ⟨m',hm',heq⟩ := s.in_field p _ (tagValue_ne_dummy s.tag m) hm
  have heq' : m' = m := (candidateEncode_injective.comp s.tagInj) heq
  exact heq' ▸ hm'

theorem range_invariant (s : LookupData E h Q) (p q : P) (hpq : E p q) :
    range (s.out p) = range (s.out q) := by
  change range (epiTable s.en (h p) (s.rank p)) = range (epiTable s.en (h q) (s.rank q))
  rw [← s.rank_eq hpq]
  exact epiTable_range_transport s.enMeas p (epi_refl _) (epi_symm ((s.pRed p q).mp hpq)) _

theorem countably_varying (s : LookupData E h Q) (p : P) :
    (s.out '' {q | E p q}).Countable := by
  classical
  let V := s.out '' {q | E p q}
  have hrep (v : V) : ∃ q, E p q ∧ s.out q = v.val := v.property
  choose q hqE hqo using hrep
  let C (i : Fin (s.rank p + 2)) := range ((h p).val (i.val+1))
  haveI (i : Fin (s.rank p + 2)) : Countable (C i) := (Set.countable_range _).to_subtype
  let K (v : V) (i : Fin (s.rank p + 2)) : C i :=
    ⟨(h (q v)).val i.val,by
      change (h (q v)).val i.val ∈ range ((h p).val (i.val+1))
      have he : range ((h p).val (i.val+1)) = range ((h (q v)).val (i.val+1)) :=
        (s.pRed _ _).mp (hqE v) (i.val+1)
      exact (congrArg (fun k => (h (q v)).val i.val ∈ k) he).mpr ((h (q v)).property i.val).1⟩
  have hi : Injective K := by
    intro v w heq
    have hv := s.rank_eq (hqE v)
    have hw := s.rank_eq (hqE w)
    have hpre : rawPrefix (h (q v)).val (s.rank p) = rawPrefix (h (q w)).val (s.rank p) :=
      funext fun i => congrArg Subtype.val (congrFun heq i)
    have he' := epiTable_eq_of_prefix s.enMeas p (epi_symm ((s.pRed _ _).mp (hqE v)))
      (epi_symm ((s.pRed _ _).mp (hqE w))) hpre
    apply Subtype.ext
    rw [← hqo v, ← hqo w]
    change epiTable s.en (h (q v)) (s.rank (q v)) = epiTable s.en (h (q w)) (s.rank (q w))
    rw [← hv,← hw]
    exact he'
  exact (Injective.countable hi).to_set

end LookupData

theorem exists_finite_rank_lookup {P M : Type*}
    [MeasurableSpace P] [StandardBorelSpace P] [MeasurableSpace M] [StandardBorelSpace M]
    [StandardBorelSpace B] (E : Setoid P) {h : P → EPiDomain B} (hh : Measurable h)
    (hR : ∀ p q, E p q ↔ epi (h p) (h q))
    {Q : Set (P × M)} (hQ : MeasurableSet Q)
    (hcount : ∀ p, {m | (p,m) ∈ Q}.Countable)
    (hne : ∀ p, ∃ m, (p,m) ∈ Q)
    (hQI : ∀ p q, E p q → ∀ m, ((p,m) ∈ Q ↔ (q,m) ∈ Q)) :
    ∃ (j : M → Cantor) (out : P → ℕ → Cantor), Measurable j ∧ Injective j ∧ Measurable out ∧
      (∀ p, ∃ m, tagValue j m ∈ range (out p)) ∧
      (∀ p m, tagValue j m ∈ range (out p) → (p,m) ∈ Q) ∧
      (∀ p q, E p q → range (out p) = range (out q)) ∧
      ∀ p, (out '' {q | E p q}).Countable := by
  let : StandardBorelSpace (EPiDomain B) := EPiTrace.standardEPi
  let F : Setoid (EPiDomain B) := ⟨epi,⟨epi_refl,epi_symm,epi_trans⟩⟩
  obtain ⟨H,hH,hHC,_,hHE⟩ := exists_invariant_exact_countable_hull E F
    EPiTrace.measurableSet_epi hh hR hQ hcount hQI
  obtain ⟨j,e,hj,hji,he,heR⟩ := total_enum_with_dummy hH hHC
  let s : LookupData E h Q := ⟨j,e,hj,hji,he,
    fun p y h => (heR y).trans (congrArg (fun S => insert dummy (tagValue j '' S))
      (Set.ext (hHE p y (epi_symm h)))),hh,hR,hne⟩
  exact ⟨j,s.out,hj,hji,s.measurable_out,s.out_nonempty,s.out_sub,s.range_invariant,s.countably_varying⟩

end ActualLookup

end InvariantsUniversality.FreshHull

end


@[expose] public section

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Topology
set_option linter.style.haveILetI false

namespace InvariantsUniversality.FreshExtract

open JPCube (Cantor)
open CubeTrace (actualCylinder isOpen_actualCylinder)
open FreshHull (isCaptured capture capture_eq_iff dummy measurable_capture)

abbrev Baire := ℕ → ℕ
abbrev Prefix (n : ℕ) := Fin n → ℕ

theorem exists_Gδ_continuity {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : X → Y} (hf : Measurable f) :
    ∃ C : Set X, IsGδ C ∧ Dense C ∧ ContinuousOn f C := by
  obtain ⟨b,hbC,_,hb⟩ := exists_countable_basis Y
  haveI : Countable b := hbC.to_subtype
  have approx (v : b) := (hf (hb.isOpen v.property).measurableSet).residualEq_isOpen
  choose U hU he using approx
  have good : ∀ᶠ x in residual X, ∀ v : b, f x ∈ v.val ↔ x ∈ U v :=
    eventually_countable_forall.mpr fun v => eventuallyEqSet_iff.mp (he v)
  obtain ⟨C,hCG,hCD,hCE⟩ := eventually_residual.mp good
  refine ⟨C,hCG,hCD,continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  apply hb.continuous_iff.mpr
  intro v hv
  have hpre : C.domRestrict f ⁻¹' v = Subtype.val ⁻¹' U ⟨v,hv⟩ :=
    Set.ext fun x => hCE x.val x.property ⟨v,hv⟩
  rw [hpre]
  exact (hU _).preimage continuous_subtype_val

theorem residual_preserved {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {S : Set Y} (hS : S ∈ residual Y) : f ⁻¹' S ∈ residual X := by
  have hM : IsMeagre Sᶜ := by simpa [IsMeagre] using hS
  have hN := (CubeTrace.isMeagre_homeo_preimage f Sᶜ).mpr hM
  simpa [IsMeagre,preimage_compl] using hN

theorem residual_prod_left {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} (ha : A ∈ residual X) : Prod.fst ⁻¹' A ∈ residual (X × Y) := by
  have hm : IsMeagre Aᶜ := by simpa [IsMeagre] using ha
  have hm' := hm.preimage_of_isOpenMap (α := X × Y) (β := X) continuous_fst isOpenMap_fst
  simpa [IsMeagre,preimage_compl] using hm'

theorem residual_prod_left_reflect {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BaireSpace Y] [SecondCountableTopology Y] [Nonempty Y] {A : Set X} (ha : Prod.fst ⁻¹' A ∈ residual (X × Y)) :
    A ∈ residual X := by
  have hh := TauCeti.eventually_eventually_left_of_mem_residual ha
  exact hh.mono fun _ hz => (dense_of_mem_residual hz).nonempty.choose_spec

theorem prefix_sub_open {O : Set Baire} (hO : IsOpen O) {z : Baire} (hz : z ∈ O) :
    ∃ n : ℕ, actualCylinder (X := fun _ => ℕ) (fun i : Fin n => z i.val) ⊆ O := by
  obtain ⟨I,W,hW,hIW⟩ := isOpen_pi_iff.mp hO z hz
  obtain ⟨N,hN⟩ := I.bddAbove
  refine ⟨N+1,fun a ha => hIW ?_⟩
  intro i hi
  have hlt : i < N+1 := Nat.lt_succ_of_le (hN hi)
  exact (ha ⟨i,hlt⟩).symm ▸ (hW _ hi).2

theorem captured_residual {f : Baire → Cantor}
    (hf : Measurable f) (hc : (range f).Countable) :
    ∀ᶠ z in residual Baire, f z ≠ dummy → ∃ n : ℕ,
      isCaptured f (fun i : Fin n => z i.val) (f z) := by
  haveI : Countable (range f) := hc.to_subtype
  have hAp (v : range f) :=
    (measurableSet_eq_fun hf (measurable_const (a := v.val))).residualEq_isOpen
  choose O hO hEq using hAp
  have hg : ∀ᶠ z in residual Baire, ∀ v : range f, f z = v.val ↔ z ∈ O v :=
    eventually_countable_forall.mpr fun v => eventuallyEqSet_iff.mp (hEq v)
  filter_upwards [hg] with z hz hd
  let v : range f := ⟨f z, mem_range_self z⟩
  have hz' : z ∈ O v := (hz v).mp rfl
  obtain ⟨n,hn⟩ := prefix_sub_open (hO v) hz'
  refine ⟨n,?_⟩
  dsimp [isCaptured,IsMeagre]
  filter_upwards [eventuallyEqSet_iff.mp (hEq v)] with a ha
  exact fun hbad => hbad.1 (ha.mpr (hn hbad.2))

def capturedPairs {X : Type*} (φ : X × Baire → X × Baire) (f : X → Cantor) : Set (X × Baire) :=
  {p | f (φ p).1 = dummy ∨ ∃ (n : ℕ) (t : Prefix n), p.2 ∈ actualCylinder (X := fun _ => ℕ) t ∧
    capture (fun z => f (φ (p.1,z)).1) t = f (φ p).1}

theorem measurable_capturedPairs {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {φ : X × Baire → X × Baire} (hφ : Measurable φ) {f : X → Cantor} (hf : Measurable f) :
    MeasurableSet (capturedPairs φ f) := by
  have hlabel : Measurable (fun p : X × Baire => f (φ p).1) := hf.comp (measurable_fst.comp hφ)
  have hcap (n : ℕ) (t : Prefix n) :
      Measurable (fun x : X => capture (fun z => f (φ (x,z)).1) t) := measurable_capture hlabel t
  rw [show capturedPairs φ f = {p | f (φ p).1 = dummy} ∪
      (⋃ n : ℕ, ⋃ t : Prefix n, {p : X × Baire | p.2 ∈ actualCylinder (X := fun _ => ℕ) t} ∩
       {p | capture (fun z => f (φ (p.1,z)).1) t = f (φ p).1}) by ext p; simp [capturedPairs]]
  exact (hlabel (measurableSet_singleton dummy)).union (MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun t => (measurable_snd (isOpen_actualCylinder (X := fun _ => ℕ) t).measurableSet).inter
      (measurableSet_eq_fun ((hcap n t).comp measurable_fst) hlabel))

theorem residual_capturedPairs {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] [BorelSpace (X × Baire)]
    {φ : X × Baire → X × Baire} (hφ : Measurable φ) {f : X → Cantor} (hf : Measurable f)
    (hc : ∀ x, (range (fun z => f (φ (x,z)).1)).Countable) :
    capturedPairs φ f ∈ residual (X × Baire) := by
  apply (measurable_capturedPairs hφ hf).baireMeasurableSet.eventually_eventually_left_iff_mem_residual.mp
  refine Eventually.of_forall fun x => ?_
  have hm : Measurable (fun z => f (φ (x,z)).1) :=
    (hf.comp (measurable_fst.comp hφ)).comp measurable_prodMk_left
  filter_upwards [captured_residual hm (hc x)] with z hz
  by_cases he : f (φ (x,z)).1 = dummy
  · exact Or.inl he
  · obtain ⟨n,hn⟩ := hz he
    exact Or.inr ⟨n,fun i => z i.val,fun _ => rfl,(capture_eq_iff he).mpr hn⟩

/-- For generic inputs, a non-dummy captured value extends to the full
comeager continuity set in one finite-output-prefix slice. The closure
argument does not require conditional category zero-one. -/
theorem residual_frozen_continuity_slice {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [BorelSpace (X × Baire)]
    (φ : X × Baire ≃ₜ X × Baire) (f : X → Cantor) (hf : Measurable f)
    (hc : ∀ x, (range (fun z => f (φ (x,z)).1)).Countable)
    (slice : ℕ → X → Set X)
    (hin : ∀ (x : X) (z t : Baire) (n : ℕ), (∀ i : Fin n, t i.val = z i.val) →
      (φ (x,t)).1 ∈ slice n (φ (x,z)).1)
    (hd : ∀ᶠ x in residual X, ∀ (z : Baire) (n : ℕ) (U : Set X), IsOpen U →
      (U ∩ slice n (φ (x,z)).1).Nonempty →
      ∃ t : Baire, (∀ i : Fin n, t i.val = z i.val) ∧ (φ (x,t)).1 ∈ U) :
    ∃ C : Set X, IsGδ C ∧
      ∀ᶠ y in residual X, f y ≠ dummy → ∃ n,
        (∀ U : Set X, IsOpen U → (U ∩ slice n y).Nonempty → (U ∩ (C ∩ slice n y)).Nonempty) ∧
        ∀ q ∈ C ∩ slice n y, f q = f y := by
  obtain ⟨C,hCG,hCD,hCC⟩ := exists_Gδ_continuity hf
  have hCg : {p : X × Baire | (φ p).1 ∈ C} ∈ residual (X × Baire) :=
    residual_preserved φ (residual_prod_left (residual_of_dense_Gδ hCG hCD))
  have hCx := TauCeti.eventually_eventually_left_of_mem_residual hCg
  let W := {x : X | (∀ (z : Baire) (n : ℕ) (U : Set X), IsOpen U →
      (U ∩ slice n (φ (x,z)).1).Nonempty →
      ∃ t : Baire, (∀ i : Fin n, t i.val = z i.val) ∧ (φ (x,t)).1 ∈ U) ∧
      (∀ᶠ t in residual Baire, (φ (x,t)).1 ∈ C)}
  have hW : W ∈ residual X := hd.and hCx
  have hW' : ∀ᶠ p : X × Baire in residual (X × Baire), p.1 ∈ W :=
    residual_prod_left (Y := Baire) hW
  have hA := hW'.and (show ∀ᶠ p in residual (X × Baire), p ∈ capturedPairs φ f from
    residual_capturedPairs φ.continuous.measurable hf hc)
  let good (y : X) := f y ≠ dummy → ∃ n,
    (∀ U : Set X, IsOpen U → (U ∩ slice n y).Nonempty → (U ∩ (C ∩ slice n y)).Nonempty) ∧
    ∀ q ∈ C ∩ slice n y, f q = f y
  have hGoodPre : {p : X × Baire | good (φ p).1} ∈ residual (X × Baire) := by
    filter_upwards [hA] with p hp hnd
    rcases hp with ⟨⟨hD,hC⟩,hcap | ⟨n,t,hzt,hc⟩⟩
    · exact (hnd hcap).elim
    have hloc := (capture_eq_iff hnd).mp hc
    have hte (j : Fin n) : p.2 j.val = t j := hzt j
    let U0 := actualCylinder (X := fun _ => ℕ) t
    have hMix (U : Set X) (hU : IsOpen U) (hne : (U ∩ slice n (φ p).1).Nonempty) :
        ∃ z ∈ U ∩ (C ∩ slice n (φ p).1), f z = f (φ p).1 := by
      obtain ⟨a,ha,hau⟩ := hD p.2 n U hU hne
      let V : Set Baire := U0 ∩ (fun z => (φ (p.1,z)).1) ⁻¹' U
      have hVo : IsOpen V := (isOpen_actualCylinder (X := fun _ => ℕ) t).inter
        (hU.preimage (continuous_fst.comp (φ.continuous.comp (continuous_const.prodMk continuous_id))))
      have hVe : V.Nonempty := ⟨a,⟨fun i => (ha i).trans (hte i),hau⟩⟩
      have hcc : IsMeagre ({a : Baire | (φ (p.1,a)).1 ∉ C} : Set Baire) := by
        dsimp [IsMeagre]
        filter_upwards [hC] with z hz
        exact fun hn => hn hz
      obtain ⟨a,ha,hav⟩ := (dense_of_mem_residual (hloc.union hcc)).exists_mem_open hVo hVe
      have hh : (φ (p.1,a)).1 ∈ slice n (φ p).1 :=
        hin p.1 p.2 a n (fun i => (hav.1 i).trans (hte i).symm)
      have hf' : f (φ (p.1,a)).1 = f (φ p).1 := not_not.mp (fun hn => ha (Or.inl ⟨hn,hav.1⟩))
      have hc' : (φ (p.1,a)).1 ∈ C := not_not.mp (fun hn => ha (Or.inr hn))
      exact ⟨_,⟨hav.2,hc',hh⟩,hf'⟩
    refine ⟨n,fun U hU hne => let ⟨y,hy,_⟩ := hMix U hU hne; ⟨y,hy⟩,?_⟩
    intro q hq
    by_contra hn
    have hopen : IsOpen {a : C | f a.val ≠ f (φ p).1} :=
      (isClosed_eq hCC.domRestrict continuous_const).isOpen_compl
    obtain ⟨U,hU,heq⟩ := isOpen_induced_iff.mp hopen
    have hqU : q ∈ U := by
      have hqC : (⟨q,hq.1⟩ : C) ∈ {a : C | f a.val ≠ f (φ p).1} := hn
      have hh : (⟨q,hq.1⟩ : C) ∈ Subtype.val ⁻¹' U := heq.symm ▸ hqC
      exact hh
    obtain ⟨z,hz,he⟩ := hMix U hU ⟨q,hqU,hq.2⟩
    have hzbad : (⟨z,hz.2.1⟩ : C) ∈ {a : C | f a.val ≠ f (φ p).1} :=
      heq ▸ (show (⟨z,hz.2.1⟩ : C) ∈ Subtype.val ⁻¹' U from hz.1)
    exact hzbad he
  have hGR : Prod.fst ⁻¹' {y | good y} ∈ residual (X × Baire) := by
    have H := residual_preserved φ.symm hGoodPre
    simpa [preimage_preimage,Function.comp_def] using H
  exact ⟨C,hCG,residual_prod_left_reflect hGR⟩

end InvariantsUniversality.FreshExtract
end


@[expose] public section

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Topology
set_option linter.style.haveILetI false

namespace InvariantsUniversality.FreshAction
open JPCube (Cantor)
open CubeTrace (Grid)
abbrev Tail := ℕ → Cantor
abbrev Tails := ℕ → Tail
abbrev Raw := Grid × Tails
abbrev Baire := ℕ → ℕ
abbrev Swaps := List (ℕ × ℕ)

def swapList (k : ℕ) : Swaps :=
  (Encodable.decode k : Option Swaps).getD []

theorem swapList_surj : Surjective swapList :=
  fun l => ⟨Encodable.encode l,by simp [swapList]⟩

def listPerm : Swaps → Equiv.Perm ℕ
  | [] => Equiv.refl _
  | v :: l => (Equiv.swap v.1 v.2).trans (listPerm l)

theorem listPerm_moved_finite (l : Swaps) : {j | listPerm l j ≠ j}.Finite := by
  induction l with
  | nil => simp [listPerm]
  | cons p l ih =>
    apply ((((Set.finite_singleton p.2).insert p.1).union ih)).subset
    intro j hj
    by_contra! h
    have hne₁ : j ≠ p.1 := fun h' => h (Or.inl (Or.inl h'))
    have hne₂ : j ≠ p.2 := fun h' => h (Or.inl (Or.inr h'))
    have hi : listPerm l j = j := not_not.mp (fun h' => h (Or.inr h'))
    exact hj (by simpa only [listPerm,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hne₁ hne₂] using hi)

def rowAction (k : ℕ) (x : Tail) : Tail := x ∘ listPerm (swapList k)
def rowInverse (k : ℕ) (x : Tail) : Tail := x ∘ (listPerm (swapList k)).symm

theorem continuous_evaluate_nat {A : Type*} [TopologicalSpace A] :
    Continuous (fun p : (ℕ → A) × ℕ => p.1 p.2) := by
  rw [continuous_def]
  intro U hU
  rw [show (fun p : (ℕ → A) × ℕ => p.1 p.2) ⁻¹' U =
    ⋃ i : ℕ, {p | p.1 i ∈ U} ∩ {p | p.2 = i} by
      ext p
      constructor
      · intro hp
        exact mem_iUnion.mpr ⟨p.2,hp,rfl⟩
      · intro hp
        obtain ⟨i,ha,hi⟩ := mem_iUnion.mp hp
        change p.2 = i at hi
        change p.1 p.2 ∈ U
        rw [hi]
        exact ha]
  exact isOpen_iUnion fun i =>
    (hU.preimage ((continuous_apply i).comp continuous_fst)).inter
      (show IsOpen ((Prod.snd : (ℕ → A) × ℕ → ℕ) ⁻¹' {i}) from
        (isOpen_discrete ({i} : Set ℕ)).preimage continuous_snd)

def act (a : Raw) (z : Baire) : Raw := (a.1, fun j => rowAction (z j) (a.2 j))

def unact (a : Raw) (z : Baire) : Raw := (a.1, fun j => rowInverse (z j) (a.2 j))

theorem continuous_act : Continuous (fun p : Raw × Baire => act p.1 p.2) := by
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j => ?_)
  refine continuous_pi fun i => ?_
  have h1 : Continuous (fun p : Raw × Baire => p.1.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have h2 : Continuous (fun p : Raw × Baire => listPerm (swapList (p.2 j)) i) :=
    (continuous_of_discreteTopology (f := fun k => listPerm (swapList k) i)).comp
      ((continuous_apply j).comp continuous_snd)
  exact continuous_evaluate_nat.comp (h1.prodMk h2)

theorem continuous_unact : Continuous (fun p : Raw × Baire => unact p.1 p.2) := by
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j => ?_)
  refine continuous_pi fun i => ?_
  have h1 : Continuous (fun p : Raw × Baire => p.1.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have h2 : Continuous (fun p : Raw × Baire => (listPerm (swapList (p.2 j))).symm i) :=
    (continuous_of_discreteTopology (f := fun k => (listPerm (swapList k)).symm i)).comp
      ((continuous_apply j).comp continuous_snd)
  exact continuous_evaluate_nat.comp (h1.prodMk h2)

def moveHomeo : (Raw × Baire) ≃ₜ Raw × Baire where
  toEquiv := {
    toFun := fun p => (act p.1 p.2,p.2)
    invFun := fun p => (unact p.1 p.2,p.2)
    left_inv := by
      intro p
      refine Prod.ext (Prod.ext rfl (funext fun j => funext fun i => ?_)) rfl
      exact congrArg (p.1.2 j) ((listPerm (swapList (p.2 j))).apply_symm_apply i)
    right_inv := by
      intro p
      refine Prod.ext (Prod.ext rfl (funext fun j => funext fun i => ?_)) rfl
      exact congrArg (p.1.2 j) ((listPerm (swapList (p.2 j))).symm_apply_apply i)
  }
  continuous_toFun := continuous_act.prodMk continuous_snd
  continuous_invFun := continuous_unact.prodMk continuous_snd

def prefixSlice (n : ℕ) (a : Raw) : Set Raw :=
  {b | b.1 = a.1 ∧ ∀ i < n, b.2 i = a.2 i}

theorem prefixSlice_closed (n : ℕ) (a : Raw) : IsClosed (prefixSlice n a) := by
  rw [show prefixSlice n a = {b : Raw | b.1 = a.1} ∩
    (⋂ i : Fin n, {b : Raw | b.2 i.val = a.2 i.val}) by
      ext b
      simp only [prefixSlice,mem_ofPred_eq,mem_inter_iff,mem_iInter]
      refine and_congr_right fun _ => ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩]
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_iInter fun i => isClosed_eq ((continuous_apply i.val).comp continuous_snd) continuous_const)

theorem prefixSlice_act (a : Raw) (z t : Baire) (n : ℕ)
    (hc : ∀ i : Fin n, t i.val = z i.val) :
    (moveHomeo (a,t)).1 ∈ prefixSlice n (moveHomeo (a,z)).1 :=
  ⟨rfl,fun j hj => congrArg (fun l => rowAction l (a.2 j)) (hc ⟨j,hj⟩)⟩

def DenseTails (w : Tail) : Prop := ∀ N : ℕ, Dense (w '' {i | N ≤ i})

theorem row_can_permute_into {w : Tail} (hD : DenseTails w)
    (I : Finset ℕ) (L : ℕ) (hI : ∀ j ∈ I, j < L)
    (V : ℕ → Set Cantor) (hV : ∀ j ∈ I, IsOpen (V j) ∧ (V j).Nonempty) :
    ∃ l : Swaps, (∀ i ∈ I, w (listPerm l i) ∈ V i) ∧
       ∀ j < L, j ∉ I → listPerm l j = j := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨[],by simp [listPerm]⟩
  | @insert i I hi ih =>
    obtain ⟨l,hl,hfix⟩ := ih (fun j hj => hI j (Finset.mem_insert_of_mem hj))
      (fun j hj => hV j (Finset.mem_insert_of_mem hj))
    have hiL := hI i (Finset.mem_insert_self _ _)
    obtain ⟨N,hN⟩ := (listPerm_moved_finite l).bddAbove
    obtain ⟨_,⟨j,hj,rfl⟩,hv⟩ := (hD (max L (N+1))).exists_mem_open
      (hV i (Finset.mem_insert_self _ _)).1 (hV i (Finset.mem_insert_self _ _)).2
    have hjfix : listPerm l j = j := by
      by_contra! hh
      have hw := hN (show j ∈ {k | listPerm l k ≠ k} from hh)
      have hN' := (le_max_right L (N+1)).trans hj
      omega
    have hjL := (le_max_left L (N+1)).trans hj
    have hij : i ≠ j := by omega
    refine ⟨(i,j)::l,?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simpa [listPerm,hjfix] using hv
      · have hn₁ : a ≠ i := fun h => hi (h ▸ ha')
        have hn₂ : a ≠ j := by have := hI a ha; omega
        simpa [listPerm,Equiv.swap_apply_of_ne_of_ne hn₁ hn₂] using hl a ha'
    · intro a ha hn
      have hn₁ : a ≠ i := fun h => hn (Finset.mem_insert.mpr (Or.inl h))
      have hn₂ : a ≠ j := by omega
      have hna : a ∉ I := fun ha => hn (Finset.mem_insert_of_mem ha)
      simpa [listPerm,Equiv.swap_apply_of_ne_of_ne hn₁ hn₂] using hfix a ha hna

theorem dense_rowAction {w : Tail} (hw : DenseTails w) :
    Dense (range (fun k : ℕ => rowAction k w)) := by
  rw [dense_iff_inter_open]
  intro O ho hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp ho x hx
  obtain ⟨N,hN⟩ := I.bddAbove
  obtain ⟨l,hl,_⟩ := row_can_permute_into hw I (N+1)
    (fun i hi => Nat.lt_succ_of_le (hN hi)) V
    (fun i hi => ⟨(hV i hi).1,⟨x i,(hV i hi).2⟩⟩)
  obtain ⟨k,hk⟩ := swapList_surj l
  refine ⟨rowAction k w,?_,mem_range_self k⟩
  exact hsub (fun i hi => by simpa [rowAction,hk] using hl i hi)

theorem action_dense_in_slice (a : Raw) (hD : ∀ i, DenseTails (a.2 i))
    (z : Baire) (n : ℕ) (U : Set Raw) (hU : IsOpen U)
    (hne : (U ∩ prefixSlice n (act a z)).Nonempty) :
    ∃ t : Baire, (∀ i : Fin n, t i.val = z i.val) ∧ act a t ∈ U := by
  classical
  obtain ⟨y,hy,hyS⟩ := hne
  let V : Set Tails := (fun w => (a.1,w)) ⁻¹' U
  have hVy : y.2 ∈ V := by
    change (a.1,y.2) ∈ U
    have he : y = (a.1,y.2) := Prod.ext hyS.1 rfl
    exact he ▸ hy
  obtain ⟨I,W,hW,hsub⟩ := isOpen_pi_iff.mp
    (hU.preimage (continuous_const.prodMk continuous_id)) y.2 hVy
  have can (i : ℕ) : ∃ k, (i < n → k = z i) ∧ (i ∈ I → rowAction k (a.2 i) ∈ W i) := by
    by_cases hsmall : i < n
    · refine ⟨z i,fun _ => rfl,fun hi => ?_⟩
      have he : y.2 i = rowAction (z i) (a.2 i) := hyS.2 i hsmall
      exact he ▸ (hW i hi).2
    · by_cases hi : i ∈ I
      · obtain ⟨_,hk,⟨k,rfl⟩⟩ := dense_iff_inter_open.mp (dense_rowAction (hD i))
          (W i) (hW i hi).1 ⟨_,(hW i hi).2⟩
        exact ⟨k,fun h => (hsmall h).elim,fun _ => hk⟩
      · exact ⟨0,fun h => (hsmall h).elim,fun h => (hi h).elim⟩
  choose t ht using can
  exact ⟨t,fun i => (ht i.val).1 i.isLt,hsub (fun i hi => (ht i).2 hi)⟩

theorem polishRaw : PolishSpace Raw := by
  letI : PolishSpace Cantor := (PolishSpace.mk : PolishSpace (ℕ → Bool))
  letI : PolishSpace Tail := (PolishSpace.mk : PolishSpace (ℕ → ℕ → Bool))
  letI : PolishSpace Tails := (PolishSpace.mk : PolishSpace (ℕ → ℕ → ℕ → Bool))
  exact PolishSpace.mk

theorem residual_tails_hit (N : ℕ) (U : Set Cantor) (hU : IsOpen U) (hne : U.Nonempty) :
    {w : Tail | ∃ k ≥ N, w k ∈ U} ∈ residual Tail := by
  classical
  have he : {w : Tail | ∃ k ≥ N, w k ∈ U} =
    ⋃ i : {k : ℕ // N ≤ k}, (fun w : Tail => w i.val) ⁻¹' U := by
    ext w; simp
  apply residual_of_dense_open
  · rw [he]
    exact isOpen_iUnion fun i => hU.preimage (continuous_apply i.val)
  · rw [dense_iff_inter_open]
    intro O hO hn
    obtain ⟨w,hw⟩ := hn
    obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp hO w hw
    obtain ⟨L,hL⟩ := I.bddAbove
    let k := max N (L+1)
    have hk : k ∉ I := fun hi => by
      have h := hL hi
      have hh := le_max_right N (L+1)
      change L+1 ≤ k at hh
      omega
    obtain ⟨x,hx⟩ := hne
    let v := Function.update w k x
    refine ⟨v,hsub ?_,⟨k,le_max_left _ _,by simpa [v] using hx⟩⟩
    intro i hi
    have hj : i ≠ k := fun h => hk (h ▸ hi)
    simpa [v,Function.update_of_ne hj] using (hV i hi).2

theorem residual_denseTails :
    ∀ᶠ a : Raw in residual Raw, ∀ i, DenseTails (a.2 i) := by
  obtain ⟨b,hbC,_,hb⟩ := exists_countable_basis Cantor
  haveI : Countable b := hbC.to_subtype
  have hh (i N : ℕ) (U : b) : ∀ᶠ a : Raw in residual Raw,
      U.val.Nonempty → ∃ k ≥ N, a.2 i k ∈ U.val := by
    by_cases hne : U.val.Nonempty
    · have ht := residual_tails_hit N U.val (hb.isOpen U.property) hne
      have hoe : IsOpenMap (fun a : Raw => a.2 i) :=
        (isOpenMap_eval i).comp isOpenMap_snd
      have hco := (continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : Raw → Tails))
      have hm : IsMeagre ({w : Tail | ∃ k ≥ N, w k ∈ U.val}ᶜ) := by simpa [IsMeagre] using ht
      have hp := hm.preimage_of_isOpenMap hco hoe
      have ht' : ∀ᶠ a : Raw in residual Raw, ∃ k ≥ N, a.2 i k ∈ U.val := by
        change {a : Raw | ∃ k, N ≤ k ∧ a.2 i k ∈ U.val} ∈ residual Raw
        simpa [IsMeagre,preimage_compl] using hp
      exact ht'.mono fun _ ha _ => ha
    · exact Eventually.of_forall fun _ hn => (hne hn).elim
  have H := eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun N =>
    eventually_countable_forall.mpr (hh i N)
  filter_upwards [H] with a ha i N
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨V,hV,hxV,hsub⟩ := hb.exists_subset_of_mem_open hx hU
  obtain ⟨k,hk,hak⟩ := ha i N ⟨V,hV⟩ ⟨x,hxV⟩
  exact ⟨a.2 i k,hsub hak,⟨k,hk,rfl⟩⟩

theorem dense_cantor_compl_singleton (x : Cantor) : Dense ({x}ᶜ : Set Cantor) := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hn
  obtain ⟨a,ha⟩ := hn
  obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp hU a ha
  obtain ⟨k,hk⟩ := I.exists_notMem
  let b := Function.update a k (!(x k))
  refine ⟨b,hsub ?_,?_⟩
  · intro i hi
    have hj : i ≠ k := fun h => hk (h ▸ hi)
    simpa [b,Function.update_of_ne hj] using (hV i hi).2
  · intro hb
    have he : b k = x k := congrFun (mem_singleton_iff.mp hb) k
    simp [b] at he

def varyAtom (a : Raw) (i k : ℕ) (x : Cantor) : Raw :=
  (a.1,Function.update a.2 i (Function.update (a.2 i) k x))

theorem continuous_varyAtom (a : Raw) (i k : ℕ) : Continuous (varyAtom a i k) := by
  refine continuous_const.prodMk (continuous_pi fun j => ?_)
  by_cases hj : j = i
  · subst j
    refine continuous_pi fun l => ?_
    by_cases hl : l = k
    · subst l
      convert (continuous_id : Continuous (id : Cantor → Cantor)) using 1
      ext x m
      simp
    · simpa [varyAtom,Function.update_of_ne hl] using
        (continuous_const : Continuous (fun _ : Cantor => a.2 i l))
  · simpa [varyAtom,Function.update_of_ne hj] using
      (continuous_const : Continuous (fun _ : Cantor => a.2 j))

theorem varyAtom_isSame (a : Raw) (i k : ℕ) : varyAtom a i k (a.2 i k) = a := by
  simp [varyAtom]

theorem varyAtom_same_slice {a : Raw} {n : ℕ} (v : prefixSlice n a) {i : ℕ} (hi : n ≤ i)
    (k : ℕ) (x : Cantor) : varyAtom v.val i k x ∈ prefixSlice n a := by
  refine ⟨v.property.1,fun j hj => ?_⟩
  have he : j ≠ i := by omega
  simpa [varyAtom,Function.update_of_ne he] using v.property.2 j hj

theorem atomAvoid_slice_dense {a : Raw} {n i : ℕ} (hi : n ≤ i) (k : ℕ) (x : Cantor) :
    Dense {v : prefixSlice n a | v.val.2 i k ≠ x} := by
  rw [dense_iff_inter_open]
  intro U hU hn
  obtain ⟨p,hp⟩ := hn
  let G (y : Cantor) : prefixSlice n a := ⟨varyAtom p.val i k y,varyAtom_same_slice p hi k y⟩
  have hG : Continuous G := (continuous_varyAtom p.val i k).subtype_mk _
  have hp' : p.val.2 i k ∈ G ⁻¹' U := by
    have he : G (p.val.2 i k) = p := Subtype.ext (varyAtom_isSame p.val i k)
    exact (congrArg (fun q => q ∈ U) he).mpr hp
  obtain ⟨y,hy,hy'⟩ := (dense_cantor_compl_singleton x).exists_mem_open (hU.preimage hG) ⟨_,hp'⟩
  exact ⟨G y,hy',by simpa [G,varyAtom] using hy⟩

theorem residual_atomAvoid_slice {a : Raw} {n i : ℕ} (hi : n ≤ i) (x : Cantor) :
    ∀ᶠ p : prefixSlice n a in residual (prefixSlice n a), ∀ k, p.val.2 i k ≠ x := by
  apply eventually_countable_forall.mpr
  intro k
  refine residual_of_dense_open ?_ (atomAvoid_slice_dense hi k x)
  have h : Continuous (fun v : prefixSlice n a => v.val.2 i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  exact (isClosed_eq h continuous_const).isOpen_compl

end InvariantsUniversality.FreshAction
end


@[expose] public section

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Topology
set_option linter.style.haveILetI false

namespace InvariantsUniversality.FreshMarked

open JPCube (Cantor)
open CubeTrace (Grid)
open FreshAction
open MarkedRoster (RawBase Base rawBaseGood baseHomeoRawGood isGδ_rawBaseGood)
open FreshExtract (residual_preserved)

def assemble (a : Raw) (i : ℕ) : ℕ → Cantor
  | 0 => a.1 i
  | k+1 => a.2 i k

def splitBase (a : RawBase) : Raw := (fun i => a i 0,fun i k => a i (k+1))

def rawHomeo : RawBase ≃ₜ Raw where
  toEquiv := {
    toFun := splitBase
    invFun := assemble
    left_inv := fun a => funext fun i => funext fun k => by cases k <;> rfl
    right_inv := fun _ => rfl
  }
  continuous_toFun :=
    (continuous_pi fun i => (continuous_apply 0).comp (continuous_apply i)).prodMk
      (continuous_pi fun i => continuous_pi fun k =>
        (continuous_apply (k+1)).comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i => continuous_pi fun k => by
    cases k with
    | zero => exact (continuous_apply i).comp continuous_fst
    | succ k => exact (continuous_apply k).comp ((continuous_apply i).comp continuous_snd)

def rawOfBase (a : Base) : Raw := rawHomeo (baseHomeoRawGood a).val

theorem rawOfBase_data (a : Base) (i : ℕ) : assemble (rawOfBase a) i = (a i).val :=
  congrFun (rawHomeo.left_inv _) i

theorem rawOfBase_injective : Injective rawOfBase :=
  fun _ _ h => baseHomeoRawGood.injective (Subtype.ext (rawHomeo.injective h))

theorem measurable_rawOfBase : Measurable rawOfBase :=
  (measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (measurable_pi_apply i)))).prodMk
  (measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply (j+1)).comp (measurable_subtype_coe.comp (measurable_pi_apply i))))

theorem range_rowAction (a : Raw) (z : Baire) (i : ℕ) :
    range (assemble (act a z) i) = range (assemble a i) := by
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    cases k with
    | zero => exact ⟨0,rfl⟩
    | succ k => exact ⟨listPerm (swapList (z i)) k + 1,rfl⟩
  · rintro ⟨k,rfl⟩
    cases k with
    | zero => exact ⟨0,rfl⟩
    | succ k =>
      refine ⟨(listPerm (swapList (z i))).symm k + 1,?_⟩
      exact congrArg (a.2 i) ((listPerm (swapList (z i))).apply_symm_apply k)

theorem eventual_rowAction (a : Raw) (z : Baire) (i : ℕ) :
    MarkedRoster.eventuallyEqual (assemble (act a z) i) (assemble a i) := by
  obtain ⟨N,hN⟩ := (listPerm_moved_finite (swapList (z i))).bddAbove
  refine ⟨N+2,fun k hk => ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    have hfix : listPerm (swapList (z i)) k = k := by
      by_contra hh
      have hh' := hN (show k ∈ {j | listPerm (swapList (z i)) j ≠ j} from hh)
      omega
    change a.2 i (listPerm (swapList (z i)) k) = a.2 i k
    rw [hfix]

theorem rawOrbit_headT (a : Raw) (z t : Baire) {p q : Base}
    (hp : rawOfBase p = act a z) (hq : rawOfBase q = act a t) : MarkedRoster.HeadT p q := by
  have hp' (i : ℕ) : (p i).val = assemble (act a z) i := by
    rw [← hp,rawOfBase_data]
  have hq' (i : ℕ) : (q i).val = assemble (act a t) i := by
    rw [← hq,rawOfBase_data]
  constructor
  · intro i
    change range (p i).val = range (q i).val ∧ MarkedRoster.eventuallyEqual (p i).val (q i).val
    rw [hp',hq',range_rowAction,range_rowAction]
    exact ⟨rfl,MarkedRoster.eventuallyEqual_equivalence.trans (eventual_rowAction a z i)
      (MarkedRoster.eventuallyEqual_equivalence.symm (eventual_rowAction a t i))⟩
  · refine ⟨0,fun i _ => ?_⟩
    change (p i).val 0 = (q i).val 0
    rw [hp',hq']
    rfl

theorem rawBase_Baire : BaireSpace RawBase := by
  have : PolishSpace Raw := polishRaw
  have : BaireSpace Raw := inferInstance
  exact rawHomeo.symm.baireSpace

theorem rawBase_good_dense : Dense rawBaseGood := by
  classical
  have : BaireSpace RawBase := rawBase_Baire
  have h (i j k : ℕ) (hn : j ≠ k) : Dense {a : RawBase | a i j ≠ a i k} := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨a,ha⟩ := hne
    let f (c : Cantor) : RawBase := (varyAtom ((fun _ _ => false),a) i k c).2
    have hf : Continuous f :=
      continuous_snd.comp (continuous_varyAtom ((fun _ _ => false),a) i k)
    have ha' : a i k ∈ f ⁻¹' U := by
      have he : f (a i k) = a := congrArg Prod.snd (varyAtom_isSame ((fun _ _ => false),a) i k)
      exact (congrArg (fun t => t ∈ U) he).mpr ha
    obtain ⟨c,hc,hc'⟩ := (dense_cantor_compl_singleton (a i j)).exists_mem_open
      (hU.preimage hf) ⟨_,ha'⟩
    have he₁ : f c i j = a i j := by simp [f,varyAtom,Function.update_of_ne hn]
    have he₂ : f c i k = c := by simp [f,varyAtom]
    refine ⟨f c,hc',?_⟩
    change f c i j ≠ f c i k
    rw [he₁,he₂]
    exact Ne.symm hc
  have hp (i j k : ℕ) : ∀ᶠ a : RawBase in residual RawBase, j ≠ k → a i j ≠ a i k := by
    by_cases hn : j ≠ k
    · have ho : IsOpen {a : RawBase | a i j ≠ a i k} :=
        (isClosed_eq ((continuous_apply j).comp (continuous_apply i))
          ((continuous_apply k).comp (continuous_apply i))).isOpen_compl
      exact (show ∀ᶠ a : RawBase in residual RawBase, a i j ≠ a i k from
        residual_of_dense_open ho (h i j k hn)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have H := eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j =>
    eventually_countable_forall.mpr (hp i j)
  exact dense_of_mem_residual (H.mono fun _ h i j k he => not_not.mp (fun hn => h i j k hn he))

theorem residual_on_base {A : Set Raw} (hA : A ∈ residual Raw) :
    rawOfBase ⁻¹' A ∈ residual Base := by
  have : BaireSpace RawBase := rawBase_Baire
  have hp := residual_preserved rawHomeo hA
  obtain ⟨C,hCS,hCG,hCD⟩ := mem_residual.mp hp
  have hd : Dense ((Subtype.val : rawBaseGood → RawBase) ⁻¹' C) := by
    have hh := Dense.inter_of_Gδ isGδ_rawBaseGood hCG rawBase_good_dense hCD
    rw [Subtype.dense_iff]
    have he : (Subtype.val : rawBaseGood → RawBase) '' ((Subtype.val : rawBaseGood → RawBase) ⁻¹' C) =
        rawBaseGood ∩ C := by rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
    rw [he]
    exact fun x _ => hh x
  have hr : (Subtype.val : rawBaseGood → RawBase) ⁻¹' C ∈ residual rawBaseGood :=
    residual_of_dense_Gδ (hCG.preimage continuous_subtype_val) hd
  exact mem_of_superset (residual_preserved baseHomeoRawGood hr) (fun x hx => hCS hx)

open MarkedRoster (HeadT field field_invariant measurable_field no_positive_frozen_mark_thinning)
open FreshHull (dummy candidateEncode candidateEncode_measurable candidateEncode_injective candidateEncode_ne_dummy
  tagValue exists_finite_rank_lookup)
open FreshExtract (residual_frozen_continuity_slice)
open EPiToken (EPiDomain epi)

structure MarkLists (D : Set Base) where
  tags : Grid → Cantor
  out : D → ℕ → Cantor
  tagsMeas : Measurable tags
  tagsInj : Injective tags
  outMeas : Measurable out
  outNe : ∀ p : D, ∃ m, tagValue tags m ∈ range (out p)
  outSub : ∀ (p : D) m, tagValue tags m ∈ range (out p) → m ∈ field p.val
  outInv : ∀ p q : D, HeadT p.val q.val → range (out p) = range (out q)
  outCnt : ∀ p : D, (out '' {q : D | HeadT p.val q.val}).Countable

namespace MarkLists
variable {D : Set Base}

def thin (s : MarkLists D) (p : Base) : Set Grid :=
  {m | ∃ hp : p ∈ D, tagValue s.tags m ∈ range (s.out ⟨p,hp⟩)}

theorem thin_nonempty (s : MarkLists D) (p : Base) (hp : p ∈ D) : (s.thin p).Nonempty := by
  obtain ⟨m,hm⟩ := s.outNe ⟨p,hp⟩
  exact ⟨m,hp,hm⟩

theorem thin_invariant (s : MarkLists D) (p q : Base) (hp : p ∈ D) (hq : q ∈ D) (hh : HeadT p q) :
    s.thin p = s.thin q := by
  have he := s.outInv ⟨p,hp⟩ ⟨q,hq⟩ hh
  ext m
  constructor
  · rintro ⟨hp',hm⟩
    exact ⟨hq,he ▸ hm⟩
  · rintro ⟨hq',hm⟩
    exact ⟨hp,he.symm ▸ hm⟩

def frozen (s : MarkLists D) (n : ℕ) : Set Base :=
  {p | p ∈ D ∧ ∀ m ∈ s.thin p, ∀ i ≥ n, m i = (p i).val 0}

abbrev embedRaw {D : Set Base} (p : D) : Raw := rawOfBase p.val

theorem measurableEmbedding_embedRaw {D : Set Base} (hD : MeasurableSet D) :
    MeasurableEmbedding (@embedRaw D) :=
  measurable_rawOfBase.measurableEmbedding rawOfBase_injective |>.comp
    (MeasurableEmbedding.subtype_coe hD)

theorem tags_embedding (s : MarkLists D) : MeasurableEmbedding (tagValue s.tags) :=
  (candidateEncode_measurable.comp s.tagsMeas).measurableEmbedding
    (candidateEncode_injective.comp s.tagsInj)

noncomputable def decodeTag (s : MarkLists D) : Cantor → Grid :=
  Function.extend (tagValue s.tags) id (fun _ _ _ => false)

theorem decodeTag_measurable (s : MarkLists D) : Measurable s.decodeTag :=
  s.tags_embedding.measurable_extend measurable_id measurable_const

theorem decodeTag_correct (s : MarkLists D) (m : Grid) :
    s.decodeTag (tagValue s.tags m) = m :=
  s.tags_embedding.injective.extend_apply _ _ _

theorem measurable_frozen (s : MarkLists D) (hD : MeasurableSet D) (n : ℕ) :
    MeasurableSet (s.frozen n) := by
  let E (k : ℕ) (i : ℕ) : Set D :=
    {p | s.decodeTag (s.out p k) i = (p.val i).val 0}
  let G (k : ℕ) : Set D := {p | s.out p k ∈ range (tagValue s.tags)}
  have hE (k i : ℕ) : MeasurableSet (E k i) :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp
      (s.decodeTag_measurable.comp ((measurable_pi_apply k).comp s.outMeas)))
      ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
        ((measurable_pi_apply i).comp measurable_subtype_coe)))
  have hG (k : ℕ) : MeasurableSet (G k) :=
    ((measurable_pi_apply k).comp s.outMeas) s.tags_embedding.measurableSet_range
  let V : Set D := ⋂ k, (G k)ᶜ ∪ (⋂ i ∈ {i : ℕ | n ≤ i}, E k i)
  have hV : MeasurableSet V := MeasurableSet.iInter (fun k => (hG k).compl.union
    (MeasurableSet.biInter (Set.to_countable _) fun i _ => hE k i))
  have he : Subtype.val '' V = s.frozen n := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      refine ⟨q.property,?_⟩
      rintro m ⟨hq',k,hk⟩ i hi
      have hc : q ∈ (G k)ᶜ ∪ (⋂ i ∈ {i : ℕ | n ≤ i}, E k i) := mem_iInter.mp hq k
      have hh : q ∈ G k := ⟨m,hk.symm⟩
      have he' : q ∈ E k i := mem_iInter.mp (mem_iInter.mp (hc.resolve_left (fun h => h hh)) i) hi
      change s.decodeTag (s.out q k) i = (q.val i).val 0 at he'
      have hk' : s.out q k = tagValue s.tags m := hk
      rw [hk',s.decodeTag_correct] at he'
      exact he'
    · rintro ⟨hp,h⟩
      refine ⟨⟨p,hp⟩,?_ ,rfl⟩
      apply mem_iInter.mpr
      intro k
      by_cases hkg : (⟨p,hp⟩ : D) ∈ G k
      · obtain ⟨m,hm⟩ := hkg
        refine Or.inr (mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_)
        change s.decodeTag (s.out ⟨p,hp⟩ k) i = (p i).val 0
        rw [← hm,s.decodeTag_correct]
        exact h m ⟨hp,k,hm.symm⟩ i hi
      · exact Or.inl hkg
  rw [← he]
  exact (MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hV

def encodeOut (s : MarkLists D) (p : D) : Cantor := candidateEncode (CubeTrace.flatten (s.out p))

theorem encodeOut_measurable (s : MarkLists D) : Measurable s.encodeOut :=
  candidateEncode_measurable.comp (CubeTrace.continuous_flatten.measurable.comp s.outMeas)

theorem encodeOut_ne_dummy (s : MarkLists D) (p : D) : s.encodeOut p ≠ dummy :=
  candidateEncode_ne_dummy _

noncomputable def rawCode (s : MarkLists D) : Raw → Cantor :=
  Function.extend (@embedRaw D) s.encodeOut (fun _ => dummy)

theorem rawCode_measurable (s : MarkLists D) (hD : MeasurableSet D) : Measurable s.rawCode :=
  (measurableEmbedding_embedRaw hD).measurable_extend s.encodeOut_measurable measurable_const

theorem rawCode_at (s : MarkLists D) (p : D) : s.rawCode (embedRaw p) = s.encodeOut p :=
  (rawOfBase_injective.comp Subtype.val_injective).extend_apply _ _ _

theorem rawCode_off (s : MarkLists D) {x : Raw} (h : x ∉ range (@embedRaw D)) :
    s.rawCode x = dummy := Function.extend_apply' _ _ _ h

theorem orbit_code_countable (s : MarkLists D) (a : Raw) :
    (range fun z : Baire => s.rawCode (act a z)).Countable := by
  classical
  by_cases H : ∃ (z : Baire) (p : D), embedRaw p = act a z
  · obtain ⟨z,p,hp⟩ := H
    refine ((s.outCnt p).image (fun L => candidateEncode (CubeTrace.flatten L)) |>.insert dummy).mono ?_
    rintro _ ⟨t,rfl⟩
    by_cases ht : act a t ∈ range (@embedRaw D)
    · obtain ⟨q,hq⟩ := ht
      have he := rawOrbit_headT a z t hp hq
      exact Or.inr ⟨s.out q,⟨q,he,rfl⟩,(hq.symm ▸ s.rawCode_at q).symm⟩
    · exact Or.inl (s.rawCode_off ht)
  · refine (countable_singleton dummy).mono ?_
    rintro _ ⟨z,rfl⟩
    exact s.rawCode_off (fun ⟨p,hp⟩ => H ⟨z,p,hp⟩)

theorem frozen_from_dense_slice (s : MarkLists D) (p : D)
    (n : ℕ) (C : Set Raw) (hCG : IsGδ C)
    (hCD : ∀ U : Set Raw, IsOpen U → (U ∩ prefixSlice n (embedRaw p)).Nonempty →
      (U ∩ (C ∩ prefixSlice n (embedRaw p))).Nonempty)
    (hCC : ∀ q ∈ C ∩ prefixSlice n (embedRaw p), s.rawCode q = s.rawCode (embedRaw p)) :
    p.val ∈ s.frozen n := by
  refine ⟨p.property,?_⟩
  rintro m ⟨hp,hm⟩ i hi
  let S := prefixSlice n (embedRaw p)
  let : PolishSpace Raw := polishRaw
  let : PolishSpace S := (prefixSlice_closed n (embedRaw p)).polishSpace
  have hS : Nonempty S := ⟨⟨embedRaw p,rfl,fun _ _ => rfl⟩⟩
  let C' : Set S := Subtype.val ⁻¹' C
  have hcG : IsGδ C' := hCG.preimage continuous_subtype_val
  have hcD : Dense C' := by
    rw [dense_iff_inter_open]
    intro U hU hUn
    obtain ⟨V,hV,hVU⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x,hx⟩ := hUn
    have hVx : x.val ∈ V := by
      have hxr : x ∈ Subtype.val ⁻¹' V := hVU.symm ▸ hx
      exact hxr
    obtain ⟨y,hy,hc,hs⟩ := hCD V hV ⟨x.val,hVx,x.property⟩
    exact ⟨⟨y,hs⟩,hVU ▸ (show (⟨y,hs⟩ : S) ∈ Subtype.val ⁻¹' V from hy),hc⟩
  have hAvoid : ∀ᶠ q : S in residual S, ∀ k, q.val.2 i k ≠ m i :=
    residual_atomAvoid_slice hi (m i)
  obtain ⟨q,hq⟩ := (dense_of_mem_residual ((show ∀ᶠ q : S in residual S, q ∈ C' from
    residual_of_dense_Gδ hcG hcD).and hAvoid)).nonempty
  have hqCode := hCC q.val ⟨hq.1,q.property⟩
  have hqRaw : q.val ∈ range (@embedRaw D) := by
    by_contra hn
    exact s.encodeOut_ne_dummy p ((s.rawCode_at p).symm.trans (hqCode.symm.trans (s.rawCode_off hn)))
  obtain ⟨v,hv⟩ := hqRaw
  have hCode : s.encodeOut v = s.encodeOut p := by
    rw [← s.rawCode_at v,hv,hqCode,s.rawCode_at]
  have hOut : s.out v = s.out p :=
    (candidateEncode_injective.comp CubeTrace.injective_flatten) hCode
  have hm' : tagValue s.tags m ∈ range (s.out v) := hOut.symm ▸ hm
  have hvField := s.outSub v m hm'
  obtain ⟨k,hkm⟩ := hvField.1 i
  have he : (v.val i).val = assemble q.val i := by
    rw [← hv]
    exact (rawOfBase_data v.val i).symm
  cases k with
  | zero =>
    have hh : q.val.1 i = (p.val i).val 0 := congrFun q.property.1 i
    exact hkm.symm.trans ((congrFun he 0).trans hh)
  | succ k =>
    exact (hq.2 k ((congrFun he (k+1)).symm.trans hkm)).elim

theorem some_nonmeagre_frozen (s : MarkLists D) (hD : MeasurableSet D) (hpos : ¬ IsMeagre D) :
    ∃ n, ¬ IsMeagre (s.frozen n) := by
  let : PolishSpace Raw := polishRaw
  letI : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ → Bool))
  letI : BorelSpace Grid := inferInstanceAs (BorelSpace (ℕ → Cantor))
  letI : BorelSpace Tails := inferInstanceAs (BorelSpace (ℕ → Grid))
  letI : BorelSpace Raw := inferInstanceAs (BorelSpace (Grid × Tails))
  have hDensity : ∀ᶠ a : Raw in residual Raw, ∀ (z : Baire) (n : ℕ) (U : Set Raw),
      IsOpen U → (U ∩ prefixSlice n (moveHomeo (a,z)).1).Nonempty →
      ∃ t, (∀ i : Fin n, t i.val = z i.val) ∧ (moveHomeo (a,t)).1 ∈ U :=
    residual_denseTails.mono fun a ha => action_dense_in_slice a ha
  obtain ⟨C,hCG,hgood⟩ := residual_frozen_continuity_slice moveHomeo s.rawCode
    (s.rawCode_measurable hD) s.orbit_code_countable prefixSlice prefixSlice_act hDensity
  have hb : ∀ᶠ p : Base in residual Base, p ∈ D → ∃ n, p ∈ s.frozen n := by
    have hg := residual_on_base hgood
    filter_upwards [hg] with p hp hpD
    have hnd : s.rawCode (rawOfBase p) ≠ dummy :=
      (s.rawCode_at ⟨p,hpD⟩).trans_ne (s.encodeOut_ne_dummy ⟨p,hpD⟩)
    obtain ⟨n,h1,h2⟩ := hp hnd
    exact ⟨n,s.frozen_from_dense_slice ⟨p,hpD⟩ n C hCG h1 h2⟩
  by_contra! hn
  have hm := isMeagre_iUnion hn
  apply hpos
  dsimp [IsMeagre]
  filter_upwards [hb,hm] with p hp hpnot
  exact fun hPD => let ⟨n,hn'⟩ := hp hPD; hpnot (mem_iUnion.mpr ⟨n,hn'⟩)

theorem no_markLists (s : MarkLists D) (hD : MeasurableSet D) (hpos : ¬ IsMeagre D) : False := by
  obtain ⟨n,hn⟩ := s.some_nonmeagre_frozen hD hpos
  letI : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ → Bool))
  letI : BorelSpace Tail := inferInstanceAs (BorelSpace (ℕ → Cantor))
  letI : BorelSpace MarkedRoster.Row := inferInstanceAs (BorelSpace ({a : ℕ → Cantor | Injective a} : Set _))
  letI : SecondCountableTopology MarkedRoster.Row :=
    inferInstanceAs (SecondCountableTopology ({a : ℕ → Cantor | Injective a} : Set _))
  letI : BorelSpace Base := inferInstanceAs (BorelSpace (ℕ → MarkedRoster.Row))
  refine no_positive_frozen_mark_thinning (s.frozen n) (Finset.range n) s.thin
    (s.measurable_frozen hD n).baireMeasurableSet hn ?_ ?_ ?_
  · intro _ hp
    exact s.thin_nonempty _ hp.1
  · intro _ hp _ hq he
    exact s.thin_invariant _ _ hp.1 hq.1 he
  · intro _ hp m hm i hi
    exact hp.2 m hm i (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h)))

end MarkLists

/-- Exact Edition VII mr:fresh, including every nonmeager Borel
restriction of the literal head presentation. -/
theorem marked_head_not_epi_on_nonmeagre (D : Set Base) (hD : MeasurableSet D)
    (hpos : ¬ IsMeagre D) :
    ¬ ∃ h : D → EPiDomain EPiToken.Cantor, Measurable h ∧
      ∀ p q, HeadT p.val q.val ↔ epi (h p) (h q) := by
  rintro ⟨h,hh,hr⟩
  let : StandardBorelSpace D := hD.standardBorel
  let E := Setoid.comap (fun p : D => p.val) HeadT
  let Q : Set (D × Grid) := {p | p.2 ∈ field p.1.val}
  have hQ : MeasurableSet Q := measurable_field.preimage
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨j,out,hj,hi,ho,hN,hSub,hInv,hCnt⟩ := exists_finite_rank_lookup E hh hr hQ
    (fun p => MarkedRoster.field_countable p.val) (fun p => MarkedRoster.field_nonempty p.val)
    (fun p q h m => iff_of_eq (congrArg (m ∈ ·) (field_invariant h)))
  let s : MarkLists D := ⟨j,out,hj,hi,ho,hN,hSub,hInv,hCnt⟩
  exact s.no_markLists hD hpos

theorem marked_not_epi :
    ¬ ∃ h : MarkedRoster.Marked → EPiDomain EPiToken.Cantor, Measurable h ∧
      ∀ p q, MarkedRoster.T p q ↔ epi (h p) (h q) := by
  rintro ⟨h,hh,hr⟩
  have : BaireSpace Base := MarkedRoster.baire_base
  have hpos : ¬ IsMeagre (univ : Set Base) := by
    have hne : (univ : Set Base).Nonempty := by
      let a (i : ℕ) : Cantor := fun k => decide (i = k)
      have ha : Injective a := by
        intro i j h
        have he := congrFun h i
        simpa [a,eq_comm] using he
      exact ⟨fun _ => ⟨a,ha⟩,mem_univ _⟩
    intro he
    obtain ⟨x,hx,_⟩ := (dense_of_mem_residual he).exists_mem_open isOpen_univ hne
    exact hx (mem_univ x)
  exact marked_head_not_epi_on_nonmeagre univ MeasurableSet.univ hpos
    ⟨fun p => h (MarkedRoster.headMarked p.val),
      hh.comp (MarkedRoster.measurable_headMarked.comp measurable_subtype_coe),
      fun p q => hr (MarkedRoster.headMarked p.val) (MarkedRoster.headMarked q.val)⟩

/-- The full printed mr:kz-fibres negative over the literal E₃ base,
not just the construction of fibers. -/
theorem marked_counterexample_over_EThree :
    ∃ q : Base → Grid, Measurable q ∧ MeasurableSet (MarkedRoster.graphSet q) ∧
      MeasurableSet {p : MarkedRoster.Graph q × MarkedRoster.Graph q | MarkedRoster.graphER q p.1 p.2} ∧
      (∀ p r : MarkedRoster.Graph q, MarkedRoster.graphER q p r → CubeTrace.E3 p.val.1 r.val.1) ∧
      (∀ y : Grid, Nonempty (MarkedRoster.GraphFiber q y) →
        (∃ r : MarkedRoster.GraphFiber q y → Cantor, Measurable r ∧
          ∀ p p', MarkedRoster.graphER q p.val p'.val ↔ CubeTrace.E0 (r p) (r p')) ∧
        (∃ s : Cantor → MarkedRoster.GraphFiber q y, Measurable s ∧
          ∀ b b', CubeTrace.E0 b b' ↔ MarkedRoster.graphER q (s b).val (s b').val)) ∧
      (¬ ∃ g : MarkedRoster.Graph q → Grid × Cantor, Measurable g ∧
        ∀ a b, MarkedRoster.graphER q a b ↔ CubeTrace.E3 (g a).1 (g b).1 ∧ CubeTrace.E0 (g a).2 (g b).2) := by
  obtain ⟨q,hq,hqG,hqB,hqH,hqF⟩ := MarkedRoster.marked_eThree_graph_hyperfinite_fibers
  exact ⟨q,hq,hqG,hqB,hqH,hqF,MarkedRoster.graph_not_product_of_marked_not_epi hq marked_not_epi⟩

end InvariantsUniversality.FreshMarked
end



@[expose] public section

open Set Function MeasureTheory
namespace InvariantsUniversality.EPiProduct

open EPiToken

/-- A literal product of two rank rows; successor coordinates enumerate
the Cartesian product by the fixed natural pairing. -/
def zip {B C D : Type*} (tag : B × C → D) :
    (n : ℕ) → (Level B n × Level C n) → Level D n
  | 0, u => tag u
  | n+1, u => fun k => zip tag n (u.1 (Nat.unpair k).1,u.2 (Nat.unpair k).2)

@[simp] theorem zip_pair_apply {B C D : Type*} (tag : B × C → D) (n : ℕ)
    (u : Level B (n+1)) (v : Level C (n+1)) (i j : ℕ) :
    zip tag (n+1) (u,v) (Nat.pair i j) = zip tag n (u i,v j) := by
  change zip tag n (u (Nat.unpair (Nat.pair i j)).1,v (Nat.unpair (Nat.pair i j)).2) = _
  rw [Nat.unpair_pair]

theorem zip_injective {B C D : Type*} {tag : B × C → D} (ht : Injective tag) :
    ∀ n, Injective (zip tag n) := by
  intro n
  induction n with
  | zero => exact ht
  | succ n ih =>
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have him (i j : ℕ) : (a i,b j) = (c i,d j) := by
      apply ih
      simpa only [zip_pair_apply] using congrFun h (Nat.pair i j)
    exact Prod.ext (funext fun i => congrArg Prod.fst (him i 0))
      (funext fun j => congrArg Prod.snd (him 0 j))

theorem zip_measurable {B C D : Type*} [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] {tag : B × C → D} (ht : Measurable tag) :
    ∀ n, Measurable (zip tag n) := by
  intro n
  induction n with
  | zero => exact ht
  | succ n ih =>
    apply measurable_pi_iff.mpr
    intro k
    exact ih.comp (((measurable_pi_apply (Nat.unpair k).1).comp measurable_fst).prodMk
      ((measurable_pi_apply (Nat.unpair k).2).comp measurable_snd))

theorem zip_range {B C D : Type*} (tag : B × C → D) (n : ℕ)
    (u : Level B (n+1)) (v : Level C (n+1)) :
    range (zip tag (n+1) (u,v)) = zip tag n '' (range u ×ˢ range v) := by
  ext a
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨(u (Nat.unpair k).1,v (Nat.unpair k).2),
      ⟨mem_range_self _,mem_range_self _⟩,rfl⟩
  · rintro ⟨⟨_,_⟩,⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,rfl⟩
    exact ⟨Nat.pair i j,zip_pair_apply tag n u v i j⟩

def zipTower {B C D : Type*} (tag : B × C → D)
    (x : EPiDomain B) (y : EPiDomain C) : EPiDomain D :=
  ⟨fun n => zip tag (n+1) (x.val n,y.val n),fun n => by
    obtain ⟨i,hi⟩ := (x.property n).1
    obtain ⟨j,hj⟩ := (y.property n).1
    constructor
    · refine ⟨Nat.pair i j,?_⟩
      change zip tag (n+2) (x.val (n+1),y.val (n+1)) (Nat.pair i j) =
        zip tag (n+1) (x.val n,y.val n)
      rw [zip_pair_apply,hi,hj]
    · intro k
      change range (zip tag (n+1)
        (x.val (n+1) (Nat.unpair k).1,y.val (n+1) (Nat.unpair k).2)) =
          range (zip tag (n+1) (x.val n,y.val n))
      rw [zip_range,zip_range,(x.property n).2 (Nat.unpair k).1,(y.property n).2 (Nat.unpair k).2]⟩

theorem zipTower_measurable {B C D : Type*} [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] {tag : B × C → D} (ht : Measurable tag) :
    Measurable (fun p : EPiDomain B × EPiDomain C => zipTower tag p.1 p.2) :=
  (measurable_pi_iff.mpr fun n => (zip_measurable ht (n+1)).comp
    (((measurable_pi_apply n).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
     ((measurable_pi_apply n).comp (measurable_subtype_coe.comp measurable_snd)))).subtype_mk

theorem range_product_eq_iff {B C : Type*} (u u' : ℕ → B) (v v' : ℕ → C) :
    range u ×ˢ range v = range u' ×ˢ range v' ↔ range u = range u' ∧ range v = range v' := by
  constructor
  · intro h
    constructor
    · ext a
      exact ⟨fun ha => (show (a,v 0) ∈ range u' ×ˢ range v' from h ▸ ⟨ha,mem_range_self 0⟩).1,
        fun ha => (show (a,v' 0) ∈ range u ×ˢ range v from h.symm ▸ ⟨ha,mem_range_self 0⟩).1⟩
    · ext a
      exact ⟨fun ha => (show (u 0,a) ∈ range u' ×ˢ range v' from h ▸ ⟨mem_range_self 0,ha⟩).2,
        fun ha => (show (u' 0,a) ∈ range u ×ˢ range v from h.symm ▸ ⟨mem_range_self 0,ha⟩).2⟩
  · rintro ⟨h,j⟩
    rw [h,j]

/-- Reflection is rank-by-rank as well: comparing product ranges is
equivalent to the two original range comparisons. -/
theorem zipTower_exact {B C D : Type*} {tag : B × C → D} (ht : Injective tag)
    (x x' : EPiDomain B) (y y' : EPiDomain C) :
    epi (zipTower tag x y) (zipTower tag x' y') ↔ epi x x' ∧ epi y y' := by
  have h (n : ℕ) : (range ((zipTower tag x y).val n) = range ((zipTower tag x' y').val n)) ↔
      range (x.val n) = range (x'.val n) ∧ range (y.val n) = range (y'.val n) := by
    change range (zip tag (n+1) (x.val n,y.val n)) = range (zip tag (n+1) (x'.val n,y'.val n)) ↔ _
    rw [zip_range,zip_range,(zip_injective ht n).image_injective.eq_iff]
    exact range_product_eq_iff _ _ _ _
  exact ⟨fun he => ⟨fun n => ((h n).mp (he n)).1,fun n => ((h n).mp (he n)).2⟩,
    fun he n => (h n).mpr ⟨he.1 n,he.2 n⟩⟩

def cantorPair (a : Cantor × Cantor) : Cantor :=
  fun k => if (Nat.unpair k).1 = 0 then a.1 (Nat.unpair k).2 else a.2 (Nat.unpair k).2

theorem cantorPair_injective : Injective cantorPair := by
  intro a b he
  apply Prod.ext
  · funext i
    simpa [cantorPair,Nat.unpair_pair] using congrFun he (Nat.pair 0 i)
  · funext i
    simpa [cantorPair,Nat.unpair_pair] using congrFun he (Nat.pair 1 i)

theorem cantorPair_measurable : Measurable cantorPair := by
  refine measurable_pi_iff.mpr fun k => ?_
  by_cases hz : (Nat.unpair k).1 = 0
  · simpa [cantorPair,hz,Function.comp_def] using ((measurable_pi_apply (Nat.unpair k).2).comp
      (measurable_fst : Measurable (Prod.fst : Cantor × Cantor → Cantor)))
  · simpa [cantorPair,hz,Function.comp_def] using ((measurable_pi_apply (Nat.unpair k).2).comp
      (measurable_snd : Measurable (Prod.snd : Cantor × Cantor → Cantor)))

/-- The literal binary (not unspecified countable) absorption
used in the EΠ-base sharpness paragraph of Edition VII. -/
theorem epi_binary_bireductions :
    (∃ f : EPiDomain Cantor × EPiDomain Cantor → EPiDomain Cantor, Measurable f ∧
      ∀ p q, (epi p.1 q.1 ∧ epi p.2 q.2) ↔ epi (f p) (f q)) ∧
    (∃ g : EPiDomain Cantor → EPiDomain Cantor × EPiDomain Cantor, Measurable g ∧
      ∀ x y, epi x y ↔ epi (g x).1 (g y).1 ∧ epi (g x).2 (g y).2) := by
  exact ⟨⟨fun p => zipTower cantorPair p.1 p.2,zipTower_measurable cantorPair_measurable,
    fun p q => (zipTower_exact cantorPair_injective p.1 q.1 p.2 q.2).symm⟩,
    ⟨fun x => (x,x),measurable_id.prodMk measurable_id,fun _ _ => ⟨fun h => ⟨h,h⟩,fun h => h.1⟩⟩⟩

end InvariantsUniversality.EPiProduct
end


@[expose] public section

open Set Function MeasureTheory

namespace InvariantsUniversality.EPiSharp
open JPCube (Cantor)
open CubeTrace (Grid E0 E3)
open EPiToken (EPiDomain epi)
open EPiProduct (zipTower cantorPair cantorPair_measurable cantorPair_injective zipTower_measurable zipTower_exact)
open MarkedRoster (Base Marked T graphSet Graph graphER intoGraph measurable_intoGraph GraphFiber)

abbrev EPi := EPiDomain Cantor

theorem eZero_to_epi :
    ∃ f : Cantor → EPi, Measurable f ∧ ∀ a b, E0 a b ↔ epi (f a) (f b) := by
  obtain ⟨r,hr,hrR⟩ := MarkedRoster.exists_reduction_eThree_to_epi
  let d (a : Cantor) : Grid := fun _ => a
  have hd : Measurable d := measurable_pi_iff.mpr fun _ => measurable_id
  refine ⟨r ∘ d,hr.comp hd,fun a b => ?_⟩
  exact (show E0 a b ↔ E3 (d a) (d b) from ⟨fun h _ => h,fun h => h 0⟩).trans (hrR (d a) (d b))

/-- Exact product absorption at the literal EΠ and E₀ degrees, both directions. -/
theorem epi_times_eZero_bireductions :
    (∃ f : EPi × Cantor → EPi, Measurable f ∧
      ∀ p q, (epi p.1 q.1 ∧ E0 p.2 q.2) ↔ epi (f p) (f q)) ∧
    (∃ g : EPi → EPi × Cantor, Measurable g ∧
      ∀ x y, epi x y ↔ epi (g x).1 (g y).1 ∧ E0 (g x).2 (g y).2) := by
  obtain ⟨f,hf,hfR⟩ := eZero_to_epi
  let g (p : EPi × Cantor) := zipTower cantorPair p.1 (f p.2)
  refine ⟨⟨g,(zipTower_measurable cantorPair_measurable).comp
    (measurable_fst.prodMk (hf.comp measurable_snd)),?_⟩,?_⟩
  · intro p q
    exact (and_congr_right (fun _ => hfR p.2 q.2)).trans
      (zipTower_exact cantorPair_injective p.1 q.1 (f p.2) (f q.2)).symm
  · let d : Cantor := fun _ => false
    have hd : E0 d d := (CubeTrace.e0_iff_eventual d d).mpr ⟨0,fun _ _ => rfl⟩
    exact ⟨fun x => (x,d),measurable_id.prodMk measurable_const,
      fun _ _ => ⟨fun h => ⟨h,hd⟩,fun h => h.1⟩⟩

def epiGraphSet (k : Base → EPi) : Set (EPi × Marked) :=
  {p | p.1 = k p.2.val.1}

abbrev EGraph (k : Base → EPi) := {p // p ∈ epiGraphSet k}
abbrev EGraphFiber (k : Base → EPi) (y : EPi) := {p : EGraph k // epi p.val.1 y}

theorem measurableSet_epiGraphSet {k : Base → EPi} (hk : Measurable k) :
    MeasurableSet (epiGraphSet k) := by
  let : StandardBorelSpace EPi := EPiTrace.standardEPi
  exact measurableSet_eq_fun measurable_fst
    (hk.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)))

def epiGraphER (k : Base → EPi) : Setoid (EGraph k) := Setoid.comap (fun p => p.val.2) T

theorem measurableSet_epiGraphER (k : Base → EPi) :
    MeasurableSet {p : EGraph k × EGraph k | epiGraphER k p.1 p.2} :=
  MarkedRoster.measurableSet_T.preimage
    ((measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
     (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)))

def intoEGraph (k : Base → EPi) (a : Marked) : EGraph k :=
  ⟨(k a.val.1,a),rfl⟩

theorem measurable_intoEGraph {k : Base → EPi} (hk : Measurable k) : Measurable (intoEGraph k) :=
  ((hk.comp (measurable_fst.comp measurable_subtype_coe)).prodMk measurable_id).subtype_mk

theorem epiGraph_hom {q : Base → Grid} {r : Grid → EPi}
    (hqR : ∀ a b, MarkedRoster.sameBase a b ↔ E3 (q a) (q b))
    (hrR : ∀ x y, E3 x y ↔ epi (r x) (r y)) :
    ∀ p z : EGraph (r ∘ q), epiGraphER (r ∘ q) p z → epi p.val.1 z.val.1 := by
  intro p z h
  have hp : p.val.1 = r (q p.val.2.val.1) := p.property
  have hz : z.val.1 = r (q z.val.2.val.1) := z.property
  rw [hp,hz]
  exact (hrR _ _).mp ((hqR _ _).mp h.1)

def graphForward (q : Base → Grid) (r : Grid → EPi) (p : Graph q) : EGraph (r ∘ q) :=
  intoEGraph (r ∘ q) p.val.2

def graphBackward (q : Base → Grid) (r : Grid → EPi) (p : EGraph (r ∘ q)) : Graph q :=
  intoGraph q p.val.2

theorem graphForward_measurable {q : Base → Grid} {r : Grid → EPi}
    (hq : Measurable q) (hr : Measurable r) : Measurable (graphForward q r) :=
  (measurable_intoEGraph (hr.comp hq)).comp (measurable_snd.comp measurable_subtype_coe)

theorem graphBackward_measurable {q : Base → Grid} {r : Grid → EPi}
    (hq : Measurable q) : Measurable (graphBackward q r) :=
  (measurable_intoGraph hq).comp (measurable_snd.comp measurable_subtype_coe)

theorem graph_leftInverse (q : Base → Grid) (r : Grid → EPi) :
    LeftInverse (graphBackward q r) (graphForward q r) :=
  fun p => Subtype.ext (Prod.ext p.property.symm rfl)

theorem graph_rightInverse (q : Base → Grid) (r : Grid → EPi) :
    RightInverse (graphBackward q r) (graphForward q r) :=
  fun p => Subtype.ext (Prod.ext p.property.symm rfl)

theorem graphForward_exact (q : Base → Grid) (r : Grid → EPi) (p p' : Graph q) :
    graphER q p p' ↔ epiGraphER (r ∘ q) (graphForward q r p) (graphForward q r p') := Iff.rfl

/-- Work over arbitrary target anchor, not only those in range of r.
Any nonempty new whole fiber is exactly one old whole fiber with the
same raw marked object. -/
theorem epiGraph_wholeFiber_borelIso {q : Base → Grid} {r : Grid → EPi}
    (hq : Measurable q) (hr : Measurable r) (hrR : ∀ x y, E3 x y ↔ epi (r x) (r y))
    (y : EPi) (hy : Nonempty (EGraphFiber (r ∘ q) y)) :
    ∃ x : Grid, Nonempty (GraphFiber q x) ∧
      ∃ f : EGraphFiber (r ∘ q) y → GraphFiber q x, ∃ g : GraphFiber q x → EGraphFiber (r ∘ q) y,
        Measurable f ∧ Measurable g ∧ LeftInverse g f ∧ RightInverse g f ∧
        ∀ p p', epiGraphER (r ∘ q) p.val p'.val ↔ graphER q (f p).val (f p').val := by
  obtain ⟨p₀⟩ := hy
  let x := (graphBackward q r p₀.val).val.1
  have hxy : epi (r x) y := (show p₀.val.val.1 = r x from p₀.val.property) ▸ p₀.property
  have hfor (p : EGraphFiber (r ∘ q) y) : E3 (graphBackward q r p.val).val.1 x := by
    have hp : epi (r (graphBackward q r p.val).val.1) y :=
      (show p.val.val.1 = r (graphBackward q r p.val).val.1 from p.val.property) ▸ p.property
    exact (hrR _ _).mpr (EPiTrace.epi_trans hp (EPiTrace.epi_symm hxy))
  have hback (p : GraphFiber q x) : epi (graphForward q r p.val).val.1 y := by
    have hp : epi (r p.val.val.1) (r x) := (hrR _ _).mp p.property
    have hP : (graphForward q r p.val).val.1 = r p.val.val.1 := congrArg r p.val.property.symm
    exact hP.symm ▸ EPiTrace.epi_trans hp hxy
  let f (p : EGraphFiber (r ∘ q) y) : GraphFiber q x :=
    ⟨graphBackward q r p.val,hfor p⟩
  let g (p : GraphFiber q x) : EGraphFiber (r ∘ q) y :=
    ⟨graphForward q r p.val,hback p⟩
  exact ⟨x,⟨f p₀⟩,f,g,
    ((graphBackward_measurable hq).comp measurable_subtype_coe).subtype_mk,
    ((graphForward_measurable hq hr).comp measurable_subtype_coe).subtype_mk,
    fun p => Subtype.ext (graph_rightInverse q r p.val),
    fun p => Subtype.ext (graph_leftInverse q r p.val),
    fun _ _ => Iff.rfl⟩

theorem epiGraph_wholeFiber_eZero {q : Base → Grid} {r : Grid → EPi}
    (hq : Measurable q) (hr : Measurable r)
    (hqR : ∀ a b, MarkedRoster.sameBase a b ↔ E3 (q a) (q b))
    (hrR : ∀ x y, E3 x y ↔ epi (r x) (r y))
    (y : EPi) (hy : Nonempty (EGraphFiber (r ∘ q) y)) :
    (∃ u : EGraphFiber (r ∘ q) y → Cantor, Measurable u ∧
      ∀ p p', epiGraphER (r ∘ q) p.val p'.val ↔ E0 (u p) (u p')) ∧
    (∃ u : Cantor → EGraphFiber (r ∘ q) y, Measurable u ∧
      ∀ p p', E0 p p' ↔ epiGraphER (r ∘ q) (u p).val (u p').val) := by
  obtain ⟨x,hx,f,g,hf,hg,_,hRight,hF⟩ := epiGraph_wholeFiber_borelIso hq hr hrR y hy
  obtain ⟨⟨u,hu,huR⟩,⟨v,hv,hvR⟩⟩ := MarkedRoster.graph_fiber_degree_exact hq hqR x hx
  refine ⟨⟨u ∘ f,hu.comp hf,fun p p' => (hF p p').trans (huR (f p) (f p'))⟩,
    ⟨g ∘ v,hg.comp hv,fun a b => (hvR a b).trans ?_⟩⟩
  have he := hF (g (v a)) (g (v b))
  rw [hRight (v a),hRight (v b)] at he
  exact he.symm

theorem epiGraph_not_product {k : Base → EPi} (hk : Measurable k) :
    ¬ ∃ f : EGraph k → EPi × Cantor, Measurable f ∧
      ∀ a b, epiGraphER k a b ↔ epi (f a).1 (f b).1 ∧ E0 (f a).2 (f b).2 := by
  rintro ⟨f,hf,hR⟩
  obtain ⟨⟨r,hr,hrR⟩,_⟩ := epi_times_eZero_bireductions
  exact FreshMarked.marked_not_epi ⟨r ∘ f ∘ intoEGraph k,
    hr.comp (hf.comp (measurable_intoEGraph hk)),
    fun a b => (hR (intoEGraph k a) (intoEGraph k b)).trans (hrR _ _)⟩

/-- The printed EΠ-base sharpness following `mr:kz-epi`: full Borel
graph with exact E₀ on every nonempty whole inverse class, and no total
reduction to the literal product EΠ×E₀. -/
theorem marked_counterexample_over_EPi :
    ∃ k : Base → EPi, Measurable k ∧ MeasurableSet (epiGraphSet k) ∧
      MeasurableSet {p : EGraph k × EGraph k | epiGraphER k p.1 p.2} ∧
      (∀ p q : EGraph k, epiGraphER k p q → epi p.val.1 q.val.1) ∧
      (∀ y : EPi, Nonempty (EGraphFiber k y) →
        (∃ f : EGraphFiber k y → Cantor, Measurable f ∧
          ∀ p p', epiGraphER k p.val p'.val ↔ E0 (f p) (f p')) ∧
        (∃ g : Cantor → EGraphFiber k y, Measurable g ∧
          ∀ p p', E0 p p' ↔ epiGraphER k (g p).val (g p').val)) ∧
      (¬ ∃ f : EGraph k → EPi × Cantor, Measurable f ∧
        ∀ p q, epiGraphER k p q ↔ epi (f p).1 (f q).1 ∧ E0 (f p).2 (f q).2) := by
  obtain ⟨q,hq,_,hqR⟩ := MarkedRoster.exists_embedding_base_to_EThree
  obtain ⟨r,hr,hrR⟩ := MarkedRoster.exists_reduction_eThree_to_epi
  let k : Base → EPi := r ∘ q
  have hk : Measurable k := hr.comp hq
  exact ⟨k,hk,measurableSet_epiGraphSet hk,measurableSet_epiGraphER k,epiGraph_hom hqR hrR,
    epiGraph_wholeFiber_eZero hq hr hqR hrR,epiGraph_not_product hk⟩

end InvariantsUniversality.EPiSharp
end
#print axioms InvariantsUniversality.EPiProduct.zipTower_exact
#print axioms InvariantsUniversality.EPiProduct.epi_binary_bireductions
#print axioms InvariantsUniversality.EPiSharp.epi_times_eZero_bireductions
#print axioms InvariantsUniversality.EPiSharp.epiGraph_wholeFiber_borelIso
#print axioms InvariantsUniversality.EPiSharp.marked_counterexample_over_EPi

