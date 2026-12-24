import IUPrimeChainAnalyticPruning493

open Set Function MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.PrimeChain
open PrimeExtension

def pairRead (z : Cantor) : Cantor×Cantor := (rankUnpack z 0,rankUnpack z 1)

def pairWrite (p : Cantor×Cantor) : Cantor :=
  rankPack (fun n=>if n=0 then p.1 else p.2)

@[simp] theorem pairRead_write (p : Cantor×Cantor) : pairRead (pairWrite p)=p := by
  rcases p with ⟨x,y⟩
  simp [pairRead,pairWrite]

theorem pairRead_continuous : Continuous pairRead := (rankUnpack_cont 0).prodMk (rankUnpack_cont 1)

theorem pairWrite_continuous : Continuous pairWrite := by
  apply continuous_pi
  intro i
  change Continuous (fun p : Cantor×Cantor=>(if i.unpair.1=0 then p.1 else p.2) i.unpair.2)
  by_cases h : i.unpair.1=0
  · simp only [ite_eq_left h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [ite_eq_right h]
    exact (continuous_apply _).comp continuous_snd

/-- Each fixed-rank template reads relations directly from its universal Borel set. -/
def relationAt (U : Set (Cantor×Cantor)) (c x y : Cantor) : Prop :=
  (c,pairWrite (x,y))∈U

theorem relationAt_continuous_read {Z : Type*} [TopologicalSpace Z]
    (U : Set (Cantor×Cantor)) {c x y : Z→Cantor}
    (hc : Continuous c) (hx : Continuous x) (hy : Continuous y) :
    {z | relationAt U (c z) (x z) (y z)} = (fun z=>(c z,pairWrite (x z,y z))) ⁻¹' U ∧
      Continuous (fun z=>(c z,pairWrite (x z,y z))) :=
  ⟨rfl,hc.prodMk (pairWrite_continuous.comp (hx.prodMk hy))⟩

theorem relationAt_borel {Z : Type*} [MeasurableSpace Z]
    {U : Set (Cantor×Cantor)} (mU : MeasurableSet U) {c x y : Z→Cantor}
    (mc : Measurable c) (mx : Measurable x) (my : Measurable y) :
    MeasurableSet {z | relationAt U (c z) (x z) (y z)} :=
  mU.preimage (mc.prodMk (pairWrite_continuous.measurable.comp (mx.prodMk my)))

def invalidEquivalenceCodes (U : Set (Cantor×Cantor)) : Set Cantor :=
  {c | ¬Equivalence (relationAt U c)}

theorem invalidEquivalenceCodes_analytic {U : Set (Cantor×Cantor)} (mU : MeasurableSet U) :
    AnalyticSet (invalidEquivalenceCodes U) := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  let Z := Cantor×(Cantor×Cantor×Cantor)
  let c : Z→Cantor := Prod.fst
  let x : Z→Cantor := fun p=>p.2.1
  let y : Z→Cantor := fun p=>p.2.2.1
  let z : Z→Cantor := fun p=>p.2.2.2
  have mc : Measurable c := measurable_fst
  have mx : Measurable x := measurable_fst.comp measurable_snd
  have my : Measurable y := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have mz : Measurable z := measurable_snd.comp (measurable_snd.comp measurable_snd)
  let bad : Set Z := {p|¬relationAt U (c p) (x p) (x p)} ∪
    ({p|relationAt U (c p) (x p) (y p)} ∩ {p|¬relationAt U (c p) (y p) (x p)}) ∪
    ({p|relationAt U (c p) (x p) (y p)} ∩ {p|relationAt U (c p) (y p) (z p)} ∩
      {p|¬relationAt U (c p) (x p) (z p)})
  have mb : MeasurableSet bad :=
    (((relationAt_borel mU mc mx mx).compl).union
      ((relationAt_borel mU mc mx my).inter (relationAt_borel mU mc my mx).compl)).union
      (((relationAt_borel mU mc mx my).inter (relationAt_borel mU mc my mz)).inter
        (relationAt_borel mU mc mx mz).compl)
  have ez : invalidEquivalenceCodes U = c '' bad := by
    ext p
    constructor
    · intro h
      by_contra np
      apply h
      have ref (i : Cantor) : relationAt U p i i := by
        by_contra h'
        exact np ⟨(p,i,i,i),Or.inl (Or.inl h'),rfl⟩
      have sym (i j : Cantor) (hij : relationAt U p i j) : relationAt U p j i := by
        by_contra h'
        exact np ⟨(p,i,j,j),Or.inl (Or.inr ⟨hij,h'⟩),rfl⟩
      have tr (i j k : Cantor) (hij : relationAt U p i j) (hjk : relationAt U p j k) :
          relationAt U p i k := by
        by_contra h'
        exact np ⟨(p,i,j,k),Or.inr ⟨⟨hij,hjk⟩,h'⟩,rfl⟩
      exact ⟨ref,fun h=>sym _ _ h,fun h k=>tr _ _ _ h k⟩
    · rintro ⟨⟨p,i,j,k⟩,(hi|⟨⟨hij,hjk⟩,hn⟩),rfl⟩ h
      · rcases hi with hi|⟨hij,hji⟩
        · exact hi (h.refl _)
        · exact hji (h.symm hij)
      · exact hn (h.trans hij hjk)
  rw [ez]
  exact mb.analyticSet.image_of_continuous continuous_fst

structure BorelEquivalenceCodeLayer (b : Ordinal.{0}) where
  code : Set (Cantor×Cantor)
  universal : universalOfRank b code
  witness : AnalyticWitnessTree (invalidEquivalenceCodes code)

def validCodeLayer {b : Ordinal.{0}} (L : BorelEquivalenceCodeLayer b)
    (a : CountableRank) : Set Cantor := L.witness.pruned a

theorem validCodeLayer_borel {b : Ordinal.{0}} (L : BorelEquivalenceCodeLayer b)
    (a : CountableRank) : MeasurableSet (validCodeLayer L a) := L.witness.pruned_borel a

theorem validCodeLayer_valid {b : Ordinal.{0}} (L : BorelEquivalenceCodeLayer b)
    {a : CountableRank} {p : Cantor} (hp : p∈validCodeLayer L a) : Equivalence (relationAt L.code p) := by
  have h : p∈(invalidEquivalenceCodes L.code)ᶜ := by
    rw [L.witness.complement_exhausted]
    exact mem_iUnion.mpr ⟨a,hp⟩
  exact not_not.mp h

theorem equivalence_enters_validCodeLayer {b : Ordinal.{0}} (L : BorelEquivalenceCodeLayer b)
    {p : Cantor} (h : Equivalence (relationAt L.code p)) : ∃ a,p∈validCodeLayer L a := by
  have q : p∈(invalidEquivalenceCodes L.code)ᶜ := fun hn=>hn h
  rw [L.witness.complement_exhausted] at q
  exact mem_iUnion.mp q

theorem exists_borelEquivalenceCodeLayer (b : CountableRank) (hb : 1≤b.val) :
    Nonempty (BorelEquivalenceCodeLayer b.val) := by
  obtain ⟨U,hU⟩ := universal_at_countable_rank b.val hb b.property
  obtain ⟨T⟩ := analyticWitnessTree (invalidEquivalenceCodes_analytic hU.1.measurableSet)
  exact ⟨⟨U,hU,T⟩⟩

theorem fixed_rank_equivalence_gets_code {b : Ordinal.{0}} (L : BorelEquivalenceCodeLayer b)
    {E : Cantor→Cantor→Prop} (hE : PrimeSigma b {p : Cantor×Cantor | E p.1 p.2})
    (eqE : Equivalence E) : ∃ (p : Cantor) (a : CountableRank),p∈validCodeLayer L a ∧
      ∀ x y,relationAt L.code p x y ↔ E x y := by
  obtain ⟨c,hc⟩ := L.universal.2 _ (hE.preimage pairRead_continuous)
  have eq (x y : Cantor) : relationAt L.code c x y ↔ E x y := by
    change pairWrite (x,y)∈rankSection L.code c ↔ _
    rw [hc]
    change E (pairRead (pairWrite (x,y))).1 (pairRead (pairWrite (x,y))).2 ↔ _
    rw [pairRead_write]
  have hv : Equivalence (relationAt L.code c) :=
    ⟨fun x=>(eq x x).mpr (eqE.refl _),fun h=>(eq _ _).mpr (eqE.symm ((eq _ _).mp h)),
      fun h k=>(eq _ _).mpr (eqE.trans ((eq _ _).mp h) ((eq _ _).mp k))⟩
  obtain ⟨a,ha⟩ := equivalence_enters_validCodeLayer L hv
  exact ⟨c,a,ha,eq⟩

end InvariantsUniversality.PrimeChain
