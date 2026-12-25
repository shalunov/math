import IUOrdinaryBorelCompactDecomposition
import IUCompactFibreOpenHits
import IUBorelCategoryStock
import LNEnumerate
import MarkedFinal
import CubeTrace
import TauRelations
import Mathlib.Data.Nat.Bitwise
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact

/-! Private compatible import of the literal row-choice blocks from
IUPrintedIdealChoice9101, blob 3551c58bd5e73fff76e911c3f0c9bc8b87a09d7e.
Exact ranges and hashes are recorded in receipt/row-choice.tsv.
This translation unit omits the unrelated graph-envelope chain. -/

open Set Filter Function Topology TopologicalSpace
open scoped Topology Uniformity

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open JPCube (Cantor)
open FreshExtract (Baire residual_frozen_continuity_slice)
open FreshHull (dummy)

abbrev Rows := ℕ → Cantor

def flipRow (g : ℕ) (x : Cantor) : Cantor := fun i => x i != g.testBit i

def flipRows (g : Baire) (x : Rows) : Rows := fun n => flipRow (g n) (x n)

theorem flipRow_involutive (g : ℕ) (x : Cantor) : flipRow g (flipRow g x) = x := by
  funext i
  cases hx : x i <;> cases hg : g.testBit i <;> simp [flipRow,hx,hg]

theorem flipRows_continuous : Continuous (fun p : Rows × Baire => flipRows p.2 p.1) := by
  apply continuous_pi
  intro n
  apply continuous_pi
  intro i
  let localBit (a : Bool × ℕ) := a.1 != a.2.testBit i
  have hrow : Continuous (fun p : Rows × Baire => p.1 n) :=
    (continuous_apply n : Continuous (fun r : Rows => r n)).comp continuous_fst
  have hbit : Continuous (fun p : Rows × Baire => p.1 n i) :=
    (continuous_apply i : Continuous (fun r : Cantor => r i)).comp hrow
  have hmask : Continuous (fun p : Rows × Baire => p.2 n) :=
    (continuous_apply n : Continuous (fun r : Baire => r n)).comp continuous_snd
  have ha : Continuous (fun p : Rows × Baire => (p.1 n i,p.2 n)) := hbit.prodMk hmask
  exact (continuous_of_discreteTopology : Continuous localBit).comp ha

/-- This is the actual diagonal group-action change of variables, not just
a map with dense image. An individual row uses a finite natural-number mask. -/
def flipWarp : Rows × Baire ≃ₜ Rows × Baire where
  toEquiv :=
    ⟨fun p => (flipRows p.2 p.1,p.2),fun p => (flipRows p.2 p.1,p.2),
      fun p => Prod.ext (funext fun n => flipRow_involutive (p.2 n) (p.1 n)) rfl,
      fun p => Prod.ext (funext fun n => flipRow_involutive (p.2 n) (p.1 n)) rfl⟩
  continuous_toFun := flipRows_continuous.prodMk continuous_snd
  continuous_invFun := flipRows_continuous.prodMk continuous_snd

def rowRelation (x y : Rows) : Prop := ∀ n : ℕ, TauCeti.eZero (x n) (y n)

theorem flipRows_related (g : Baire) (x : Rows) : rowRelation x (flipRows g x) := by
  intro n
  apply TauCeti.eZero_iff.mpr
  refine eventually_atTop.mpr ⟨g n + 1,?_⟩
  intro i hi
  have hpow : i < 2 ^ i := Nat.lt_two_pow_self
  have hp : g n < 2 ^ i := (Nat.le_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) hi)).trans_lt hpow
  simp [flipRows,flipRow,Nat.testBit_eq_false_of_lt hp]

def rowMask (x y : Cantor) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if x n = y n then rowMask x y n else rowMask x y n ^^^ 2^n

theorem rowMask_bit (x y : Cantor) (m i : ℕ) :
    (rowMask x y m).testBit i = if i < m then x i != y i else false := by
  induction m with
  | zero => simp [rowMask]
  | succ n ih =>
    by_cases h : i = n
    · subst i
      cases hx : x n <;> cases hy : y n <;>
        simp [rowMask,hx,hy,ih,Nat.testBit_xor]
    · have hlt : i < n + 1 ↔ i < n := by omega
      by_cases he : x n = y n
      · rw [rowMask,ite_eq_left he,ih]
        simp only [hlt]
      · rw [rowMask,ite_eq_right he,Nat.testBit_xor,Nat.testBit_two_pow_of_ne (Ne.symm h),ih]
        simp [hlt]

theorem rowMask_hits (x y : Cantor) {m i : ℕ} (h : i < m) :
    flipRow (rowMask x y m) x i = y i := by
  rw [flipRow,rowMask_bit,ite_eq_left h]
  cases x i <;> cases y i <;> rfl

theorem flipRow_xor (a b : ℕ) (x : Cantor) :
    flipRow a (flipRow b x) = flipRow (a ^^^ b) x := by
  funext i
  rw [flipRow,flipRow,flipRow,Nat.testBit_xor]
  cases x i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

theorem rowMask_of_eZero {x y : Cantor} (h : TauCeti.eZero x y) :
    ∃ g : ℕ, flipRow g x = y := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp h)
  refine ⟨rowMask x y n,?_⟩
  funext i
  by_cases hni : i < n
  · exact rowMask_hits x y hni
  · rw [flipRow,rowMask_bit,ite_eq_right hni]
    simpa using hn i (Nat.le_of_not_gt hni)

end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology
open FreshExtract (Baire residual_preserved)
open FreshHull (exists_captured_cell isCaptured)
open CubeTrace (actualCylinder isOpen_actualCylinder)
open JPCube (Cantor)

noncomputable section

def maskShift (a g : Baire) : Baire := fun n => g n ^^^ a n

theorem maskShift_involutive (a g : Baire) : maskShift a (maskShift a g) = g := by
  funext n
  simp [maskShift]

def maskShiftHomeo (a : Baire) : Baire ≃ₜ Baire where
  toEquiv := ⟨maskShift a,maskShift a,maskShift_involutive a,maskShift_involutive a⟩
  continuous_toFun := by
    refine continuous_pi fun n => ?_
    let F (m : ℕ) : ℕ := m ^^^ a n
    exact (continuous_of_discreteTopology : Continuous F).comp (continuous_apply n)
  continuous_invFun := by
    refine continuous_pi fun n => ?_
    let F (m : ℕ) : ℕ := m ^^^ a n
    exact (continuous_of_discreteTopology : Continuous F).comp (continuous_apply n)

theorem flipRows_shift (a g : Baire) (x : Rows) :
    flipRows (maskShift a g) x = flipRows g (flipRows a x) := by
  funext n
  exact (flipRow_xor (g n) (a n) (x n)).symm

theorem rowRelation_iff_flipRows (x y : Rows) :
    rowRelation x y ↔ ∃ g : Baire, flipRows g x = y := by
  constructor
  · intro h
    choose g hg using fun n => rowMask_of_eZero (h n)
    exact ⟨g,funext hg⟩
  · rintro ⟨g,rfl⟩
    exact flipRows_related g x


end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
open FreshExtract (Baire residual_preserved)
open FreshHull (exists_captured_cell isCaptured)
open CubeTrace (actualCylinder isOpen_actualCylinder)
open JPCube (Cantor)

noncomputable section


abbrev PrefixName := Σ n : ℕ, Fin n → ℕ

def cosetCell (t : PrefixName) : Set Baire := actualCylinder t.2

def cosetShift (a : Baire) (t : PrefixName) : PrefixName :=
  ⟨t.1,fun i=>t.2 i ^^^ a i.val⟩

theorem cosetShift_involutive (a : Baire) (t : PrefixName) : cosetShift a (cosetShift a t) = t := by
  cases t with
  | mk n w =>
    suffices hh : (fun i : Fin n => w i ^^^ a i.val ^^^ a i.val) = w from
      congrArg (Sigma.mk n) hh
    funext i
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem maskShift_mem_cosetShift (a g : Baire) (t : PrefixName) :
    maskShift a g ∈ cosetCell (cosetShift a t) ↔ g ∈ cosetCell t := by
  constructor <;> intro h i
  · have hh := congrArg (fun m : ℕ=>m ^^^ a i.val) (h i)
    simpa [maskShift,cosetShift,Nat.xor_assoc] using hh
  · exact congrArg (fun m : ℕ=>m ^^^ a i.val) (h i)

theorem cosetCell_nonempty (t : PrefixName) : (cosetCell t).Nonempty := by
  refine ⟨fun i=>if h : i<t.1 then t.2 ⟨i,h⟩ else 0,?_⟩
  intro i
  exact dite_eq_left i.isLt

universe w
variable {Y : Type w} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def categoryCompactGraph (D : Set (Rows×Y)) (t : PrefixName) : Set (Rows×Y) :=
  {p | ∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g p.1,p.2) ∈ D}

theorem categoryCompactGraph_borel {D : Set (Rows×Y)} (mD : MeasurableSet D)
    (t : PrefixName) : MeasurableSet (categoryCompactGraph D t) := by
  let : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ→Bool))
  let : BorelSpace Rows := inferInstanceAs (BorelSpace (ℕ→Cantor))
  let : BorelSpace Baire := inferInstanceAs (BorelSpace (ℕ→ℕ))
  let : BorelSpace (Rows×Y) := Prod.borelSpace
  let : BorelSpace ((Rows×Y)×Baire) := Prod.borelSpace
  let bad : Set ((Rows×Y)×Baire) :=
    (fun p : (Rows×Y)×Baire=>(flipRows p.2 p.1.1,p.1.2)) ⁻¹' Dᶜ
  have hf : Continuous (fun p : (Rows×Y)×Baire=>(flipRows p.2 p.1.1,p.1.2)) :=
    (flipRows_continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  have hb : MeasurableSet bad := mD.compl.preimage hf.measurable
  have he : categoryCompactGraph D t = (BorelCategory.largeParameters bad (cosetCell t))ᶜ := by
    ext p
    change (∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g p.1,p.2) ∈ D) ↔
      ¬¬ IsMeagre (BorelCategory.Section bad p ∩ cosetCell t)
    rw [not_not]
    change _ ↔ ∀ᶠ g in residual Baire, g ∈ (BorelCategory.Section bad p ∩ cosetCell t)ᶜ
    apply eventually_congr
    exact Eventually.of_forall fun _ => by simp [BorelCategory.Section,bad]; tauto
  rw [he]
  exact (BorelCategory.measurableSet_largeParameters hb (isOpen_actualCylinder t.2)).compl

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem categoryCompactGraph_closed {D : Set (Rows×Y)}
    (cD : ∀ x : Rows, IsCompact (Prod.mk x ⁻¹' D)) (t : PrefixName) (x : Rows) :
    IsClosed (Prod.mk x ⁻¹' categoryCompactGraph D t) := by
  refine IsSeqClosed.isClosed ?_
  intro q y hq hy
  have hp (n : ℕ) : ∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g x,q n) ∈ D := hq n
  filter_upwards [eventually_countable_forall.mpr hp] with g hg hG
  exact (cD (flipRows g x)).isClosed.mem_of_tendsto hy
    (Eventually.of_forall fun n=>hg n hG)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem categoryCompactGraph_compact {D : Set (Rows×Y)}
    (cD : ∀ x : Rows, IsCompact (Prod.mk x ⁻¹' D)) (t : PrefixName) (x : Rows) :
    IsCompact (Prod.mk x ⁻¹' categoryCompactGraph D t) := by
  let A := Prod.mk x ⁻¹' categoryCompactGraph D t
  obtain ⟨L,hLc,hLA,hAd⟩ := TopologicalSpace.exists_countable_dense_subset A
  let : Countable L := hLc.to_subtype
  have hR (y : L) : ∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g x,y.val) ∈ D :=
    hLA y.property
  obtain ⟨g,hg,hgt⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr hR)).exists_mem_open
    (show IsOpen (cosetCell t) from isOpen_actualCylinder (X:=fun _ : ℕ=>ℕ) t.2) (cosetCell_nonempty t)
  have hs : L ⊆ Prod.mk (flipRows g x) ⁻¹' D := fun y hy=>hg ⟨y,hy⟩ hgt
  have hs' := hAd.trans (closure_minimal hs (cD (flipRows g x)).isClosed)
  exact (cD (flipRows g x)).of_isClosed_subset (categoryCompactGraph_closed cD t x) hs'

omit [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem categoryCompactGraph_transports (D : Set (Rows×Y)) (t : PrefixName) (x : Rows) (a : Baire) :
    Prod.mk (flipRows a x) ⁻¹' categoryCompactGraph D t =
      Prod.mk x ⁻¹' categoryCompactGraph D (cosetShift a t) := by
  ext y
  have forward (b : Baire) (p : Rows) (u : PrefixName)
      (h : (flipRows b p,y) ∈ categoryCompactGraph D u) :
      (p,y) ∈ categoryCompactGraph D (cosetShift b u) := by
    let W := {g | g ∈ cosetCell u → (flipRows g (flipRows b p),y) ∈ D}
    have hW : W ∈ residual Baire := h
    have hpre := residual_preserved (maskShiftHomeo b) hW
    filter_upwards [hpre] with g hg hu
    have hctx : maskShift b g ∈ cosetCell u := by
      have he := (maskShift_mem_cosetShift b g (cosetShift b u)).mpr hu
      rwa [cosetShift_involutive] at he
    have hh : (flipRows (maskShift b g) (flipRows b p),y) ∈ D := hg hctx
    rw [← flipRows_shift,maskShift_involutive] at hh
    exact hh
  constructor
  · exact forward a x t
  · intro h
    have ep : flipRows a (flipRows a x) = x :=
      funext fun n=>flipRow_involutive (a n) (x n)
    have hQ : (flipRows a (flipRows a x),y) ∈ categoryCompactGraph D (cosetShift a t) := by
      rw [ep]
      exact h
    have h' := forward a (flipRows a x) (cosetShift a t) hQ
    rwa [cosetShift_involutive] at h'

theorem categoryCompactGraph_cover {D : ℕ→Set (Rows×Y)} (mD : ∀ n,MeasurableSet (D n))
    {P : Set (Rows×Y)} (hCover : (⋃ n,D n) = P)
    (hInv : ∀ x y, rowRelation x y → Prod.mk x ⁻¹' P = Prod.mk y ⁻¹' P)
    (x : Rows) : (⋃ n : ℕ, ⋃ t : PrefixName, Prod.mk x ⁻¹' categoryCompactGraph (D n) t) =
      Prod.mk x ⁻¹' P := by
  ext y
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨t,ht⟩ := mem_iUnion.mp hn
    have hr : ∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g x,y) ∈ D n := ht
    obtain ⟨g,hg,hgt⟩ := (dense_of_mem_residual hr).exists_mem_open
      (show IsOpen (cosetCell t) from isOpen_actualCylinder (X:=fun _ : ℕ=>ℕ) t.2) (cosetCell_nonempty t)
    rw [hInv x _ (flipRows_related g x)]
    change (flipRows g x,y) ∈ P
    rw [← hCover]
    exact mem_iUnion.mpr ⟨n,hg hgt⟩
  · intro hy
    let v : Cantor := fun _=>false
    let F (n : ℕ) (g : Baire) : Cantor :=
      if (flipRows g x,y) ∈ D n then v else fun _=>true
    have hF (n : ℕ) : Measurable (F n) := by
      apply Measurable.ite _ measurable_const measurable_const
      have hc : Continuous (fun g : Baire => (flipRows g x,y)) :=
        (flipRows_continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const
      exact (mD n).preimage hc.measurable
    have hEach (g : Baire) : ∃ n, F n g = v := by
      have hgy : y ∈ Prod.mk (flipRows g x) ⁻¹' P := hInv x _ (flipRows_related g x) ▸ hy
      change (flipRows g x,y) ∈ P at hgy
      rw [← hCover] at hgy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hgy
      exact ⟨n,ite_eq_left hn⟩
    obtain ⟨r,n,t,ht⟩ := exists_captured_cell hF hEach
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨r+1,t⟩,?_⟩⟩
    have hh : ∀ᶠ g in residual Baire, ¬(F n g ≠ v ∧ g ∈ actualCylinder t) := ht
    filter_upwards [hh] with g hg hgt
    by_contra hb
    have hne : F n g ≠ v := by
      unfold F
      rw [ite_eq_right hb]
      exact fun h=>Bool.noConfusion (congrFun h 0)
    exact hg ⟨hne,hgt⟩

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice






open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.MarkedFreeze.CanonicalCompactRead

noncomputable section

universe u v

variable {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def sec (D : Set (X×Y)) (x : X) : Set Y := Prod.mk x ⁻¹' D

def minPart (f : Y → ℝ) (D : Set (X×Y)) : Set (X×Y) :=
  {p | p ∈ D ∧ ∀ y' ∈ sec D p.1, f p.2 ≤ f y'}

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem minPart_subset (f : Y → ℝ) (D : Set (X×Y)) : minPart f D ⊆ D :=
  fun _ hp=>hp.1

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem minPart_extensional (f : Y → ℝ) {D E : Set (X×Y)} {x x' : X}
    (h : sec D x = sec E x') : sec (minPart f D) x = sec (minPart f E) x' := by
  ext y
  change (y ∈ sec D x ∧ ∀ z ∈ sec D x, f y ≤ f z) ↔
    (y ∈ sec E x' ∧ ∀ z ∈ sec E x', f y ≤ f z)
  rw [h]

theorem minPart_borel {f : Y → ℝ} (cf : Continuous f) {D : Set (X×Y)} (mD : MeasurableSet D)
    (compactD : ∀ x,IsCompact (sec D x)) : MeasurableSet (minPart f D) := by
  let Bad (q : ℚ) : Set (X×Y) := {p | (q : ℝ) < f p.2} ∩
    Prod.fst ⁻¹' {x | (sec D x ∩ f ⁻¹' Iio (q : ℝ)).Nonempty}
  have hBad (q : ℚ) : MeasurableSet (Bad q) :=
    ((isOpen_lt continuous_const (cf.comp continuous_snd)).measurableSet).inter
      ((CountableNovikov.compact_graph_open_hit_borel mD compactD
        (isOpen_Iio.preimage cf)).preimage measurable_fst)
  have he : minPart f D = D \ (⋃ q, Bad q) := by
    ext p
    constructor
    · rintro ⟨hp,hm⟩
      refine ⟨hp,?_⟩
      intro hn
      obtain ⟨q,hq,hx⟩ := mem_iUnion.mp hn
      obtain ⟨z,hz,hz'⟩ := hx
      exact (not_lt_of_ge (hm z hz)) ((show f z < (q : ℝ) from hz').trans hq)
    · rintro ⟨hp,hno⟩
      refine ⟨hp,fun z hz=>?_⟩
      by_contra! hn
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hn
      exact hno (mem_iUnion.mpr ⟨q,hq',⟨z,hz,hq⟩⟩)
  rw [he]
  exact mD.diff (MeasurableSet.iUnion hBad)

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem minPart_compact {f : Y → ℝ} (cf : Continuous f) {D : Set (X×Y)} {x : X}
    (hc : IsCompact (sec D x)) : IsCompact (sec (minPart f D) x) := by
  by_cases hne : (sec D x).Nonempty
  · obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hne cf.continuousOn
    have he : sec (minPart f D) x = sec D x ∩ {z | f z = f y} := by
      ext z
      change (z ∈ sec D x ∧ ∀ k ∈ sec D x, f z ≤ f k) ↔
        (z ∈ sec D x ∧ f z = f y)
      constructor
      · rintro ⟨hz,hh⟩
        exact ⟨hz,le_antisymm (hh y hy) (hmin hz)⟩
      · rintro ⟨hz,hh⟩
        exact ⟨hz,fun k hk=>hh.symm ▸ hmin hk⟩
    rw [he]
    exact hc.inter_right (isClosed_eq cf continuous_const)
  · have he : sec (minPart f D) x = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy=>hne ⟨y,hy.1⟩
    rw [he]
    exact isCompact_empty

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem minPart_nonempty {f : Y → ℝ} (cf : Continuous f) {D : Set (X×Y)} {x : X}
    (hc : IsCompact (sec D x)) (hne : (sec D x).Nonempty) :
    (sec (minPart f D) x).Nonempty := by
  obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn hne cf.continuousOn
  exact ⟨y,hy,fun _ hz=>hm hz⟩

def stage (f : ℕ → Y → ℝ) (D : Set (X×Y)) : ℕ → Set (X×Y)
  | 0 => D
  | n+1 => minPart (f n) (stage f D n)

theorem stage_borel {f : ℕ → Y → ℝ} (cf : ∀ n,Continuous (f n)) {D : Set (X×Y)}
    (mD : MeasurableSet D) (hc : ∀ x,IsCompact (sec D x)) :
    ∀ n, MeasurableSet (stage f D n) ∧ ∀ x,IsCompact (sec (stage f D n) x)
  | 0 => ⟨mD,hc⟩
  | n+1 => by
    have h := stage_borel cf mD hc n
    exact ⟨minPart_borel (cf n) h.1 h.2,fun x=>minPart_compact (cf n) (h.2 x)⟩

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem stage_extensional (f : ℕ → Y → ℝ) {D E : Set (X×Y)} {x x' : X}
    (h : sec D x = sec E x') : ∀ n, sec (stage f D n) x = sec (stage f E n) x'
  | 0 => h
  | n+1 => minPart_extensional (f n) (stage_extensional f h n)

def canonicalGraph (f : ℕ → Y → ℝ) (D : Set (X×Y)) : Set (X×Y) := ⋂ n,stage f D n

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem canonicalGraph_subset (f : ℕ → Y → ℝ) (D : Set (X×Y)) :
    canonicalGraph f D ⊆ D := fun _ h=>mem_iInter.mp h 0

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem canonicalGraph_extensional (f : ℕ→Y→ℝ) {D E : Set (X×Y)} {x x' : X}
    (h : sec D x = sec E x') :
    sec (canonicalGraph f D) x = sec (canonicalGraph f E) x' := by
  simp only [sec,canonicalGraph,preimage_iInter]
  exact iInter_congr (stage_extensional f h)

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem canonicalGraph_countable {f : ℕ → Y → ℝ}
    (fSep : ∀ y z, (∀ n, f n y = f n z) → y=z) {D : Set (X×Y)} (x : X) :
    (sec (canonicalGraph f D) x).Countable := by
  refine Set.Subsingleton.countable ?_
  intro y hy z hz
  apply fSep
  intro n
  have hys : y ∈ sec (minPart (f n) (stage f D n)) x := mem_iInter.mp hy (n+1)
  have hzs : z ∈ sec (minPart (f n) (stage f D n)) x := mem_iInter.mp hz (n+1)
  exact le_antisymm (hys.2 z hzs.1) (hzs.2 y hys.1)

theorem canonicalGraph_nonempty {f : ℕ → Y → ℝ} (cf : ∀ n,Continuous (f n))
    {D : Set (X×Y)} (mD : MeasurableSet D) (hc : ∀ x,IsCompact (sec D x))
    {x : X} (hne : (sec D x).Nonempty) :
    (sec (canonicalGraph f D) x).Nonempty := by
  have hh (n : ℕ) : IsCompact (sec (stage f D n) x) := (stage_borel cf mD hc n).2 x
  have hn (n : ℕ) : (sec (stage f D n) x).Nonempty := by
    induction n with
    | zero => exact hne
    | succ n ih => exact minPart_nonempty (cf n) (hh n) ih
  have he : (⋂ n : ℕ,sec (stage f D n) x).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n=>preimage_mono (minPart_subset (f n) _)) hn (hh 0) (fun n=>(hh n).isClosed)
  simpa [sec,canonicalGraph,preimage_iInter] using he

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem exists_separating_real_observables :
    ∃ f : ℕ → Y → ℝ, (∀ n,Continuous (f n)) ∧ ∀ y z, (∀ n,f n y=f n z) → y=z := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let : SeparableSpace Y := SecondCountableTopology.to_separableSpace
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
  refine ⟨fun n y=>(e y n).val,fun n=>continuous_subtype_val.comp ((continuous_apply n).comp he.continuous),?_⟩
  intro y z heq
  exact he.injective (funext fun n=>Subtype.ext (heq n))

end
end InvariantsUniversality.MarkedFreeze.CanonicalCompactRead


namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology
open CanonicalCompactRead
open JPCube (Cantor)
noncomputable section

universe v
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Actual K for the rowwise finite-flip relation. The target is arbitrary
Polish, and the enumeration is invariant only as a range, as printed. -/
theorem actual_rowRelation_compact_choice {P : Set (Rows×Y)} (mP : MeasurableSet P)
    (hInv : ∀ x x',rowRelation x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P)
    (hP : ∀ x,(Prod.mk x ⁻¹' P).Nonempty ∧ IsSigmaCompact (Prod.mk x ⁻¹' P)) :
    ∃ f : Rows→ℕ→Y, Measurable f ∧ (∀ x i,(x,f x i)∈P) ∧
      ∀ x x',rowRelation x x' → range (f x)=range (f x') := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  let : PolishSpace Rows := PolishSpace.mk
  let : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ→Bool))
  let : BorelSpace Rows := inferInstanceAs (BorelSpace (ℕ→Cantor))
  obtain ⟨D,mD,cD,hCover⟩ :=
    CountableNovikov.ordinary_borel_compact_decomposition mP (fun x=>(hP x).2)
  obtain ⟨v,cv,sep⟩ := exists_separating_real_observables (Y := Y)
  let C (n : ℕ) (t : PrefixName) : Set (Rows×Y) := categoryCompactGraph (D n) t
  let S (n : ℕ) (t : PrefixName) : Set (Rows×Y) := canonicalGraph v (C n t)
  let A : Set (Rows×Y) := ⋃ n,⋃ t,S n t
  have cm (n : ℕ) (t : PrefixName) : MeasurableSet (C n t) :=
    categoryCompactGraph_borel (mD n) t
  have cc (n : ℕ) (t : PrefixName) (x : Rows) : IsCompact (sec (C n t) x) :=
    categoryCompactGraph_compact (cD n) t x
  have mA : MeasurableSet A := MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun t=>
      MeasurableSet.iInter fun k=>(stage_borel cv (cm n t) (cc n t) k).1
  have hA (x : Rows) : (sec A x).Countable := by
    rw [show sec A x = ⋃ n : ℕ,⋃ t : PrefixName,sec (S n t) x from
      by simp [A,sec,preimage_iUnion]]
    exact countable_iUnion fun n=>countable_iUnion fun t=>canonicalGraph_countable sep x
  have hNonempty (x : Rows) : ∃ y : Y,(x,y)∈A := by
    obtain ⟨y,hy⟩ := (hP x).1
    rw [← categoryCompactGraph_cover mD hCover hInv x] at hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    obtain ⟨t,ht⟩ := mem_iUnion.mp hn
    obtain ⟨z,hz⟩ := canonicalGraph_nonempty cv (cm n t) (cc n t) ⟨y,ht⟩
    exact ⟨z,mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨t,hz⟩⟩⟩
  have hSub : A⊆P := by
    rintro ⟨x,y⟩ h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨t,ht⟩ := mem_iUnion.mp hn
    have hct : (x,y)∈C n t := canonicalGraph_subset v (C n t) ht
    have hcu : y ∈ ⋃ n : ℕ,⋃ t : PrefixName,Prod.mk x ⁻¹' categoryCompactGraph (D n) t :=
      mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨t,hct⟩⟩
    rwa [categoryCompactGraph_cover mD hCover hInv x] at hcu
  have hMove (a : Baire) (x : Rows) : sec A (flipRows a x) = sec A x := by
    ext y
    have hEq (n : ℕ) (t : PrefixName) :
        sec (S n t) (flipRows a x) = sec (S n (cosetShift a t)) x :=
      canonicalGraph_extensional v (categoryCompactGraph_transports (D n) t x a)
    constructor
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      obtain ⟨t,ht⟩ := mem_iUnion.mp hn
      have hh : y ∈ sec (S n (cosetShift a t)) x := hEq n t ▸ ht
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨cosetShift a t,hh⟩⟩
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      obtain ⟨t,ht⟩ := mem_iUnion.mp hn
      have heq := hEq n (cosetShift a t)
      rw [cosetShift_involutive] at heq
      have hh : y ∈ sec (S n (cosetShift a t)) (flipRows a x) := heq.symm ▸ ht
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨cosetShift a t,hh⟩⟩
  have hfC (x : Rows) : {y | (x,y) ∈ A}.Countable := hA x
  obtain ⟨e,he,hEq⟩ := LusinNovikov.exists_total_borel_enumerator mA hfC hNonempty
  let f (x : Rows) (n : ℕ) := e n x
  have hr (x : Rows) (y : Y) : y∈range (f x) ↔ (x,y)∈A := (hEq x y).symm
  refine ⟨f,measurable_pi_iff.mpr he,fun x n=>hSub ((hr x (f x n)).mp (mem_range_self n)),?_⟩
  intro x x' he
  obtain ⟨g,rfl⟩ := (rowRelation_iff_flipRows x x').mp he
  ext y
  rw [hr,hr]
  exact (Set.ext_iff.mp (hMove g x) y).symm

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.actual_rowRelation_compact_choice
