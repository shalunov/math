module

public import MarkedFinal

@[expose] public section

open Set Function MeasureTheory

namespace InvariantsUniversality.MarkedRank
open JPCube (Cantor)
open CubeTrace (Grid E0 E3)
open EPiToken (Level EPiDomain epi)
open MarkedRoster (Row Base Marked T R field moveMarkToHead headMarked)

abbrev RankOne := ℕ → Cantor

def jOne (a b : RankOne) : Prop := range a = range b

/-- Global countability of the finite-exhaustion row orbit. -/
theorem hyperfinite_class_countable {X : Type*} [MeasurableSpace X] {E : Setoid X}
    (hE : DJK.Hyperfinite E) (x : X) : {y | E x y}.Countable := by
  obtain ⟨S,_,_,hf,he⟩ := hE
  rw [show {y | E x y} = ⋃ n, {y | S n x y} by
    ext y
    simpa only [mem_ofPred_eq,mem_iUnion] using he x y]
  exact Set.countable_iUnion fun n => (hf n x).countable

def coordinate : ℕ → Type
  | 0 => Grid
  | _+1 => Row

instance (i : ℕ) : MeasurableSpace (coordinate i) := by
  cases i
  · exact (inferInstance : MeasurableSpace Grid)
  · exact (inferInstance : MeasurableSpace Row)

instance (i : ℕ) : StandardBorelSpace (coordinate i) := by
  cases i
  · exact (inferInstance : StandardBorelSpace Grid)
  · exact (inferInstance : StandardBorelSpace Row)

def coordinateER : (i : ℕ) → Setoid (coordinate i)
  | 0 => ⟨MarkedRoster.eventuallyEqual,MarkedRoster.eventuallyEqual_equivalence⟩
  | _+1 => R

theorem measurable_coordinateER (i : ℕ) :
    MeasurableSet {x : coordinate i × coordinate i | coordinateER i x.1 x.2} := by
  cases i
  · exact MarkedRoster.measurableSet_eventuallyEqual
  · exact MarkedRoster.measurableSet_R

abbrev Ambient := ∀ i, coordinate i
def validPCPStar : Set Ambient := {x | ∀ i, x 0 i ∈ range (x (i+1)).val}
abbrev PCPSpace := {x // x ∈ validPCPStar}

def unpackPCP (x : PCPSpace) : Marked :=
  ⟨(fun i => x.val (i+1),x.val 0),x.property⟩

def packPCP_raw (x : Marked) : Ambient
  | 0 => x.val.2
  | i+1 => x.val.1 i

def packPCP (x : Marked) : PCPSpace :=
  ⟨packPCP_raw x,x.property⟩

theorem unpack_pack (x : Marked) : unpackPCP (packPCP x) = x := by
  apply Subtype.ext
  rfl

theorem pack_unpack (x : PCPSpace) : packPCP (unpackPCP x) = x := by
  apply Subtype.ext
  funext i
  cases i <;> rfl

theorem measurable_unpackPCP : Measurable unpackPCP :=
  ((measurable_pi_iff.mpr (fun i => (measurable_pi_apply (i+1)).comp measurable_subtype_coe)).prodMk
    ((measurable_pi_apply 0).comp measurable_subtype_coe)).subtype_mk

theorem measurable_packPCP : Measurable packPCP := by
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr fun i => ?_
  cases i with
  | zero => exact measurable_snd.comp measurable_subtype_coe
  | succ i => exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_subtype_coe)

theorem measurable_validPCPStar : MeasurableSet validPCPStar := by
  have h : Measurable (fun x : Ambient => ((fun i => x (i+1)),x 0) : Ambient → Base × Grid) :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (i+1)).prodMk (measurable_pi_apply 0)
  exact MarkedRoster.measurableSet_markedSet.preimage h

def pcpComparison (x y : PCPSpace) : Prop := ∀ i, coordinateER i (x.val i) (y.val i)

theorem pcpComparison_exact (x y : PCPSpace) :
    pcpComparison x y ↔ T (unpackPCP x) (unpackPCP y) :=
  ⟨fun h => ⟨fun i => h (i+1),h 0⟩,
    fun h i => match i with | 0 => h.2 | j+1 => h.1 j⟩

theorem measurable_pcpComparison : MeasurableSet {xy : PCPSpace × PCPSpace | pcpComparison xy.1 xy.2} :=
  MarkedRoster.measurableSet_T.preimage
    ((measurable_unpackPCP.comp measurable_fst).prodMk (measurable_unpackPCP.comp measurable_snd))
    |>.congr (Set.ext fun p => (pcpComparison_exact p.1 p.2).symm)

/-- The raw projection of a marked class to the whole mark sequence is
exactly the old literal field after moving the mark to the head. -/
theorem marked_projection_eq_field (p : Marked) :
    {g : Grid | ∃ q : Marked, T p q ∧ q.val.2 = g} = field (moveMarkToHead p) := by
  ext g
  constructor
  · rintro ⟨q,h,rfl⟩
    have he := T.iseqv.trans (T.iseqv.symm (MarkedRoster.moveMarkToHead_is_equivalent p)) h
    constructor
    · intro i
      exact (he.1 i).1.symm ▸ q.property i
    · exact MarkedRoster.eventuallyEqual_equivalence.symm he.2
  · intro hg
    let a := moveMarkToHead p
    let q : Marked := ⟨(a,g),hg.1⟩
    exact ⟨q,T.iseqv.trans (MarkedRoster.moveMarkToHead_is_equivalent p)
      ⟨MarkedRoster.sameBase_equivalence.refl a,MarkedRoster.eventuallyEqual_equivalence.symm hg.2⟩,rfl⟩

theorem pcpComparison_projection_countable (x : PCPSpace) (i : ℕ) :
    {y : coordinate i | ∃ z : PCPSpace, pcpComparison x z ∧ z.val i = y}.Countable := by
  cases i with
  | zero =>
    have hm := MarkedRoster.field_countable (moveMarkToHead (unpackPCP x))
    rw [← marked_projection_eq_field] at hm
    exact hm.mono (by rintro _ ⟨z,h,rfl⟩; exact ⟨unpackPCP z,(pcpComparison_exact x z).mp h,rfl⟩)
  | succ i =>
    exact (hyperfinite_class_countable MarkedRoster.row_hyperfinite (x.val (i+1))).mono (by
      rintro _ ⟨z,h,rfl⟩
      exact h (i+1))

/-- Shani Definition 4.18 on a standard Borel product, with countability
of every actual raw coordinate projection of every whole class. -/
def IsPCPStar {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (F : ∀ i, Setoid (X i)) (D : Set (∀ i, X i)) : Prop :=
  MeasurableSet D ∧
    (∀ i, MeasurableSet {x : X i × X i | F i x.1 x.2}) ∧
    ∀ (x : D) (i : ℕ), {y : X i | ∃ z : D, (∀ j, F j (x.val j) (z.val j)) ∧ z.val i = y}.Countable

theorem literal_PCPStar : IsPCPStar coordinateER validPCPStar :=
  ⟨measurable_validPCPStar,measurable_coordinateER,pcpComparison_projection_countable⟩

/-- The exact negative answer printed as mr:shani-pcpstar, on a literal
Borel restriction of a countable product. -/
theorem literal_PCPStar_not_epi :
    IsPCPStar coordinateER validPCPStar ∧
    MeasurableSet {xy : PCPSpace × PCPSpace | pcpComparison xy.1 xy.2} ∧
    ¬ ∃ f : PCPSpace → EPiDomain Cantor, Measurable f ∧
      ∀ x y, pcpComparison x y ↔ epi (f x) (f y) := by
  refine ⟨literal_PCPStar,measurable_pcpComparison,?_⟩
  rintro ⟨f,hf,hR⟩
  apply FreshMarked.marked_not_epi
  refine ⟨f ∘ packPCP,hf.comp measurable_packPCP,fun x y => ?_⟩
  have he := pcpComparison_exact (packPCP x) (packPCP y)
  rw [unpack_pack,unpack_pack] at he
  exact he.symm.trans (hR (packPCP x) (packPCP y))


/-- The published EΠ presentation itself has the literal PCP* property.
The countable row projection is read directly from the next roster. -/
theorem epi_literal_PCPStar :
    letI (i : ℕ) : StandardBorelSpace (Level Cantor (i+1)) := EPiTrace.standardLevel (i+1)
    IsPCPStar
      (fun i => (⟨fun a b => range (fun k => a k) = range (fun k => b k),
        ⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩ : Setoid (Level Cantor (i+1))))
      {x : EPiToken.Tower Cantor | EPiToken.valid x} := by
  refine ⟨EPiTrace.measurableSet_valid,fun i => ?_,fun x i => ?_⟩
  · let : StandardBorelSpace (Level Cantor i) := EPiTrace.standardLevel i
    exact EPiTrace.measurableSet_range_eq
      (show Measurable (fun p : Level Cantor (i+1) × Level Cantor (i+1) => fun k => p.1 k) from
        measurable_pi_iff.mpr fun k => (measurable_pi_apply k).comp measurable_fst)
      (show Measurable (fun p : Level Cantor (i+1) × Level Cantor (i+1) => fun k => p.2 k) from
        measurable_pi_iff.mpr fun k => (measurable_pi_apply k).comp measurable_snd)
  · refine (Set.countable_range (f := fun k => x.val (i+1) k)).mono ?_
    rintro _ ⟨z,h,rfl⟩
    have hi : range (fun k => x.val (i+1) k) = range (fun k => z.val (i+1) k) := h (i+1)
    exact hi.symm ▸ (z.property i).1

def natLabel (n : ℕ) : Cantor := fun k => decide (n = k)

theorem natLabel_injective : Injective natLabel := by
  intro n m h
  have he := congrFun h n
  simpa [natLabel,eq_comm] using he

def tag (n : ℕ) (a : Cantor) : Cantor := EPiProduct.cantorPair (natLabel n,a)

theorem tag_injective : Injective (fun p : ℕ × Cantor => tag p.1 p.2) := by
  intro p q h
  have hx := EPiProduct.cantorPair_injective h
  have he := congrArg (Prod.snd : Cantor × Cantor → Cantor) hx
  exact Prod.ext (natLabel_injective (congrArg Prod.fst hx)) he

theorem measurable_tag (n : ℕ) : Measurable (tag n) :=
  EPiProduct.cantorPair_measurable.comp (measurable_const.prodMk measurable_id)

def joinRanges (a : ℕ → RankOne) : RankOne :=
  fun k => tag (Nat.unpair k).1 (a (Nat.unpair k).1 (Nat.unpair k).2)

theorem measurable_joinRanges : Measurable joinRanges :=
  measurable_pi_iff.mpr fun k => (measurable_tag (Nat.unpair k).1).comp
    ((measurable_pi_apply (Nat.unpair k).2).comp (measurable_pi_apply (Nat.unpair k).1))

theorem tag_mem_joinRanges (a : ℕ → RankOne) (n : ℕ) (u : Cantor) :
    tag n u ∈ range (joinRanges a) ↔ u ∈ range (a n) := by
  constructor
  · rintro ⟨k,hk⟩
    have hh : ((Nat.unpair k).1, a (Nat.unpair k).1 (Nat.unpair k).2) = (n,u) :=
      tag_injective hk
    have hn := congrArg Prod.fst hh
    have hu := congrArg Prod.snd hh
    change (Nat.unpair k).1 = n at hn
    change a (Nat.unpair k).1 (Nat.unpair k).2 = u at hu
    exact ⟨(Nat.unpair k).2,hn ▸ hu⟩
  · rintro ⟨j,rfl⟩
    exact ⟨Nat.pair n j,by simp [joinRanges,Nat.unpair_pair]⟩

theorem joinRanges_exact (a b : ℕ → RankOne) :
    jOne (joinRanges a) (joinRanges b) ↔ ∀ n, jOne (a n) (b n) := by
  constructor
  · intro h n
    ext u
    rw [← tag_mem_joinRanges a n u,← tag_mem_joinRanges b n u,h]
  · intro h
    ext u
    constructor
    · rintro ⟨k,rfl⟩
      apply (tag_mem_joinRanges b ..).mpr
      exact (h (Nat.unpair k).1) ▸ mem_range_self (Nat.unpair k).2
    · rintro ⟨k,rfl⟩
      apply (tag_mem_joinRanges a ..).mpr
      exact (h (Nat.unpair k).1).symm ▸ mem_range_self (Nat.unpair k).2

theorem eZero_to_jOne :
    ∃ f : Cantor → RankOne, Measurable f ∧ ∀ x y, E0 x y ↔ jOne (f x) (f y) := by
  let V : Set (Cantor × Cantor) := {p | TauCeti.eZero p.1 p.2}
  have hV : MeasurableSet V := by
    rw [show V = {p : Cantor × Cantor | MarkedRoster.eventuallyEqual p.1 p.2} by
      ext p
      exact TauCeti.eZero_iff_finite.trans (CubeTrace.e0_iff_eventual p.1 p.2)]
    exact MarkedRoster.measurableSet_eventuallyEqual
  let F : Setoid Cantor :=
    ⟨TauCeti.eZero,⟨fun _ => Filter.Eventually.of_forall fun _ => rfl,
      fun h => h.mono fun _ he => he.symm,fun h j => (h.and j).mono fun _ e => e.1.trans e.2⟩⟩
  have hC (x : Cantor) : {y | (x,y) ∈ V}.Countable :=
    hyperfinite_class_countable (E := F) DJK.cubeTrace_eZero_hyperfinite x
  have hN (x : Cantor) : ∃ y, (x,y) ∈ V := ⟨x,F.iseqv.refl x⟩
  obtain ⟨e,he,hRange⟩ := LusinNovikov.exists_total_borel_enumerator hV hC hN
  let f (x : Cantor) (k : ℕ) := e k x
  have hEq (x : Cantor) : range (f x) = {y | F x y} := Set.ext fun y => (hRange x y).symm
  refine ⟨f,measurable_pi_iff.mpr he,fun x y => ?_⟩
  change {n | x n ≠ y n}.Finite ↔ jOne (f x) (f y)
  rw [← TauCeti.eZero_iff_finite]
  change F x y ↔ range (f x) = range (f y)
  rw [hEq,hEq]
  constructor
  · intro h
    exact Set.ext fun z => ⟨fun he => F.iseqv.trans (F.iseqv.symm h) he,fun he => F.iseqv.trans h he⟩
  · intro h
    have hm : y ∈ {z | F y z} := F.iseqv.refl y
    rw [← h] at hm
    exact hm

theorem eThree_to_jOne :
    ∃ f : Grid → RankOne, Measurable f ∧ ∀ x y, E3 x y ↔ jOne (f x) (f y) := by
  obtain ⟨e,he,hE⟩ := eZero_to_jOne
  let F (x : Grid) (n : ℕ) := e (x n)
  exact ⟨joinRanges ∘ F,measurable_joinRanges.comp
    (measurable_pi_iff.mpr fun i => he.comp (measurable_pi_apply i)),
    fun x y => (forall_congr' fun i => hE (x i) (y i)).trans (joinRanges_exact (F x) (F y)).symm⟩

theorem marked_to_jOne :
    ∃ f : Marked → RankOne, Measurable f ∧ ∀ p q, T p q ↔ jOne (f p) (f q) := by
  obtain ⟨b,hb,_,hbR⟩ := MarkedRoster.exists_embedding_base_to_EThree
  obtain ⟨g,hg,hgR⟩ := eThree_to_jOne
  obtain ⟨e,he,heR⟩ := LusinNovikov.exists_total_borel_enumerator MarkedRoster.measurable_field
    MarkedRoster.field_countable MarkedRoster.field_nonempty
  let marks (p : Marked) (k : ℕ) := CubeTrace.flatten (e k (moveMarkToHead p))
  let base (p : Marked) := g (b p.val.1)
  let F (p : Marked) (n : ℕ) := if n = 0 then marks p else base p
  have hmarks : Measurable marks := measurable_pi_iff.mpr fun k =>
    CubeTrace.continuous_flatten.measurable.comp ((he k).comp MarkedRoster.measurable_moveMarkToHead)
  have hbase : Measurable base := hg.comp (hb.comp (measurable_fst.comp measurable_subtype_coe))
  have hF : Measurable F := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i = 0
    · simpa [F,hi] using hmarks
    · simpa [F,hi] using hbase
  have hbaseR (p q : Marked) : jOne (base p) (base q) ↔ MarkedRoster.sameBase p.val.1 q.val.1 :=
    ((hbR p.val.1 q.val.1).trans (hgR _ _)).symm
  have hRange (p : Marked) : range (marks p) = CubeTrace.flatten '' field (moveMarkToHead p) := by
    change range (CubeTrace.flatten ∘ fun k => e k (moveMarkToHead p)) = _
    rw [range_comp]
    apply congrArg (fun S => CubeTrace.flatten '' S)
    exact Set.ext fun a => (heR (moveMarkToHead p) a).symm
  have hmarkR (p q : Marked) : jOne (marks p) (marks q) ↔
      {m : Grid | ∃ a : Marked, T p a ∧ a.val.2 = m} = {m : Grid | ∃ b : Marked, T q b ∧ b.val.2 = m} := by
    unfold jOne
    rw [hRange,hRange,CubeTrace.injective_flatten.image_injective.eq_iff,
      ← marked_projection_eq_field,← marked_projection_eq_field]
  refine ⟨joinRanges ∘ F,measurable_joinRanges.comp hF,fun p q => ?_⟩
  change T p q ↔ jOne (joinRanges (F p)) (joinRanges (F q))
  rw [joinRanges_exact]
  constructor
  · intro h i
    by_cases hi : i = 0
    · simp only [F,hi,ite_true]
      apply (hmarkR p q).mpr
      ext m
      exact ⟨fun ⟨a,ha,hr⟩ => ⟨a,T.iseqv.trans (T.iseqv.symm h) ha,hr⟩,
        fun ⟨a,ha,hr⟩ => ⟨a,T.iseqv.trans h ha,hr⟩⟩
    · simpa only [F,hi,ite_false] using (hbaseR p q).mpr h.1
  · intro h
    have h1 : MarkedRoster.sameBase p.val.1 q.val.1 := (hbaseR p q).mp (by simpa [F] using h 1)
    have h2 := (hmarkR p q).mp (by simpa [F] using h 0)
    have hs : p.val.2 ∈ {m : Grid | ∃ a : Marked, T p a ∧ a.val.2 = m} :=
      ⟨p,T.iseqv.refl p,rfl⟩
    obtain ⟨a,ha,he⟩ := h2 ▸ hs
    exact ⟨h1,MarkedRoster.eventuallyEqual_equivalence.symm (he ▸ ha.2)⟩

theorem epi_to_jOne :
    ∃ f : EPiDomain Cantor → RankOne, Measurable f ∧ ∀ x y, epi x y ↔ jOne (f x) (f y) := by
  let (n : ℕ) : StandardBorelSpace (Level Cantor n) := EPiTrace.standardLevel n
  choose e he hInj using fun n =>
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (Level Cantor n)
  let F (x : EPiDomain Cantor) (n k : ℕ) := e n (x.val n k)
  have hF : Measurable F := measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun k =>
    (he n).comp ((measurable_pi_apply k).comp ((measurable_pi_apply n).comp measurable_subtype_coe))
  refine ⟨joinRanges ∘ F,measurable_joinRanges.comp hF,fun x y => ?_⟩
  change epi x y ↔ jOne (joinRanges (F x)) (joinRanges (F y))
  rw [joinRanges_exact]
  apply forall_congr'
  intro n
  let a : ℕ → Level Cantor n := fun k => x.val n k
  let b : ℕ → Level Cantor n := fun k => y.val n k
  change range a = range b ↔ range (e n ∘ a) = range (e n ∘ b)
  rw [range_comp,range_comp,(hInj n).image_injective.eq_iff]

/-- Cross-book rank-one consequence. The nonreduction uses the actual
formalized PCP* counterexample, not an assumed strict jump theorem. -/
theorem epi_strictly_below_jOne :
    (∃ f : EPiDomain Cantor → RankOne, Measurable f ∧ ∀ x y, epi x y ↔ jOne (f x) (f y)) ∧
    (¬ ∃ g : RankOne → EPiDomain Cantor, Measurable g ∧ ∀ x y, jOne x y ↔ epi (g x) (g y)) := by
  refine ⟨epi_to_jOne,?_⟩
  rintro ⟨g,hg,hgR⟩
  obtain ⟨f,hf,hfR⟩ := marked_to_jOne
  exact FreshMarked.marked_not_epi ⟨g ∘ f,hg.comp hf,fun p q => (hfR p q).trans (hgR (f p) (f q))⟩

end InvariantsUniversality.MarkedRank
end
