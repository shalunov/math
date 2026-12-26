import CohenOrdinaryFilterTruth16410

/-! The canonical generic-filter object of the existing Cohen name
quotient. The ground forms the name using all genuine conditions; only
interpretation in the same supplied filter selects its members. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000

namespace IU16410.CohenRealization
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}}

/-- Exact raw entries, with no non-pair garbage in the ground name. -/
def GenericRawName (V : ZFCModel.{0}) (P : V.obj) (C : CheckChart V) (n : V.obj) : Prop :=
  ∀ z, V.mem z n ↔ ∃ p, V.mem p P ∧ z = V.ordered (V.app C.graph p) p

/-- The actual ground check chart is a Replacement graph. Its bounded
product with the original condition set is cut by the internal graph
formula, not by a predicate mentioning the external filter. -/
theorem generic_raw_name_exists {P : V.obj} (C : CheckChart V) (hDom : V.sub P C.domain) :
    ∃! n, GenericRawName V P C n := by
  let params := push P (V.env C.graph)
  let test := fun (s : Nat → V.obj) => V.mem (s 1) (s 2) ∧ V.atPair (s 3) (s 1) (s 0)
  obtain ⟨n,rel⟩ := V.relate C.range P params test
    ((D.atom V 1 5).both (D.atPair V 6 1 0))
  have exactRaw : GenericRawName V P C n := by
    intro z
    constructor
    · intro hz
      obtain ⟨u,p,ur,pP,rfl⟩ := rel.1 _ hz
      have entry : V.atPair C.graph p u := ((rel.2 _ _ ur pP).mp hz).2
      exact ⟨p,pP,congrArg (fun x => V.ordered x p) (map_at C.coded entry).symm⟩
    · rintro ⟨p,pP,rfl⟩
      have check := C.coded.2 p (hDom p pP)
      exact (rel.2 _ _ check.1 pP).mpr ⟨pP,check.2⟩
  exact ⟨n,exactRaw,fun m hm => V.laws.ext _ _ fun z => (hm z).trans (exactRaw z).symm⟩

theorem GenericRawName.entry_iff {P n : V.obj} {C : CheckChart V}
    (h : GenericRawName V P C n) (u p : V.obj) :
    V.atPair n u p ↔ V.mem p P ∧ u = V.app C.graph p := by
  constructor
  · intro e
    obtain ⟨q,qP,eq⟩ := (h _).mp e
    obtain ⟨left,rfl⟩ := ordered_inj eq
    exact ⟨qP,left⟩
  · rintro ⟨pP,rfl⟩
    exact (h _).mpr ⟨p,pP,rfl⟩

/-- The checker is on a transitive hull of the genuine internal poset,
and every condition belongs to that chart's domain. -/
theorem actual_generic_raw_name (cover : TransitiveCover V) :
    ∃ (P : V.obj) (C : CheckChart V) (n : V.obj),
      (∀ p, V.mem p P ↔ V.AddCondition p) ∧ V.mem P C.domain ∧ GenericRawName V P C n := by
  obtain ⟨P,hP⟩ := V.poset
  obtain ⟨A,hA,PA⟩ := cover P
  obtain ⟨C,eq⟩ := check_chart_exists V A hA
  have PC : V.mem P C.domain := eq.symm ▸ PA
  obtain ⟨n,raw,_⟩ := generic_raw_name_exists C (C.transitive P PC)
  exact ⟨P,C,n,hP,PC,raw⟩

/-- Exact realized members of the canonical ground name, stated using
the coherent ground embedding and the original filter supplied to g. -/
theorem generic_raw_name_members (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F)
    {P n : V.obj} {C : CheckChart V}
    (hP : ∀ p, V.mem p P ↔ V.AddCondition p) (hDom : V.sub P C.domain)
    (raw : GenericRawName V P C n) (z : g.Domain) :
    g.mem z (g.name n) ↔ ∃ p, F.holds p ∧ groundQuotientMap cover g p = z := by
  refine (g.members z n).trans ⟨?_,?_⟩
  · rintro ⟨u,p,hp,e,eq⟩
    obtain ⟨pP,rfl⟩ := (raw.entry_iff u p).mp e
    exact ⟨p,hp,(groundQuotientMap_agrees cover g C (hDom _ pP)).trans eq⟩
  · rintro ⟨p,hp,eq⟩
    have pP := (hP _).mpr (F.condition _ hp)
    exact ⟨V.app C.graph p,p,hp,(raw.entry_iff _ _).mpr ⟨pP,rfl⟩,
      (groundQuotientMap_agrees cover g C (hDom _ pP)).symm.trans eq⟩

theorem cohen_generic_quotient_name (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) :
    ∃ n : V.obj, ∀ z : g.Domain, g.mem z (g.name n) ↔
      ∃ p, F.holds p ∧ groundQuotientMap cover g p = z := by
  obtain ⟨P,C,n,hP,PC,raw⟩ := actual_generic_raw_name cover
  exact ⟨n,generic_raw_name_members cover g hP (C.transitive P PC) raw⟩

/-- The filter itself is an object of this quotient, not a ground set
of whichever conditions were selected by the filter. -/
noncomputable def cohenGenericObject (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) : g.Domain :=
  g.name (cohen_generic_quotient_name cover g).choose

theorem cohen_generic_object_members (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (z : g.Domain) :
    g.mem z (cohenGenericObject cover g) ↔
      ∃ p, F.holds p ∧ groundQuotientMap cover g p = z :=
  (cohen_generic_quotient_name cover g).choose_spec z

/-- Literal reflection as well as preservation of the supplied
filter's membership on every original ground object. -/
theorem cohen_generic_object_ground_mem (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (p : V.obj) :
    g.mem (groundQuotientMap cover g p) (cohenGenericObject cover g) ↔ F.holds p := by
  rw [cohen_generic_object_members cover g]
  exact ⟨fun ⟨q,hq,e⟩ => groundQuotientMap_injective cover g e ▸ hq,
    fun h => ⟨p,h,rfl⟩⟩

theorem cohen_generic_object_unique (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) {z : g.Domain}
    (h : ∀ w, g.mem w z ↔ ∃ p, F.holds p ∧ groundQuotientMap cover g p = w) :
    z = cohenGenericObject cover g :=
  (BinaryNames.cohen_quotient_extensional cover g _ _).mp
    (fun w => (h w).trans (cohen_generic_object_members cover g w).symm)

/-- The exact filter object is a subset of the check image of the
original internal poset. No new quotient condition is introduced. -/
theorem cohen_generic_object_bounded (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) {P : V.obj}
    (hP : ∀ p, V.mem p P ↔ V.AddCondition p) {z : g.Domain}
    (h : g.mem z (cohenGenericObject cover g)) :
    g.mem z (groundQuotientMap cover g P) := by
  obtain ⟨p,pF,eq⟩ := (cohen_generic_object_members cover g z).mp h
  exact (groundQuotientMap_members cover g P z).mpr ⟨p,(hP _).mpr (F.condition _ pF),eq⟩

/-- Transfer across an already proved realization of this very
quotient's membership, with no reinterpretation of the filter. -/
private theorem transport_mem {F : GenericFilter V} {g : GenericOnAdd F}
    {E : ZFCModel.{0}} (e : g.Domain ≃ E.obj)
    (hm : ∀ a b, E.mem (e a) (e b) ↔ g.mem a b) (x : E.obj) (y : g.Domain) :
    E.mem x (e y) ↔ g.mem (e.symm x) y := by
  rw [← hm, e.apply_symm_apply]

/-- The exact original GenericPair fields are filled by the proved
embedding and this actual generic object. The full ZFC realization of
this quotient and the original internal Val generation are explicit
independent parameters; neither is proved or implied by this binder. -/
noncomputable def cohen_quotient_generic_pair (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (E : ZFCModel.{0})
    (e : g.Domain ≃ E.obj) (hm : ∀ a b, E.mem (e a) (e b) ↔ g.mem a b)
    (val : ∀ z : g.Domain, ∃ t : V.obj,
      E.Val (e (cohenGenericObject cover g)) (e (groundQuotientMap cover g t)) (e z)) :
    GenericPair.{0} where
  ground := V
  extension := E
  includeGround := e ∘ groundQuotientMap cover g
  injective := fun _ _ eq => groundQuotientMap_injective cover g (e.injective eq)
  membership a x := by
    refine (transport_mem e hm x _).trans ((groundQuotientMap_members cover g a _).trans ?_)
    exact exists_congr (fun p => and_congr_right (fun _ =>
      ⟨fun q => (congrArg e q).trans (e.apply_symm_apply x),
        fun q => e.injective (q.trans (e.apply_symm_apply x).symm)⟩))
  generic := e (cohenGenericObject cover g)
  conditions x h := by
    obtain ⟨p,pF,eq⟩ := (cohen_generic_object_members cover g _).mp
      ((transport_mem e hm x _).mp h)
    exact ⟨p,F.condition _ pF,(congrArg e eq).trans (e.apply_symm_apply x)⟩
  inhabited := by
    obtain ⟨p,pF⟩ := F.nonempty
    exact ⟨p,(hm _ _).mpr ((cohen_generic_object_ground_mem cover g p).mpr pF)⟩
  weaker p q hp hq pq := by
    apply (hm _ _).mpr
    apply (cohen_generic_object_ground_mem cover g q).mpr
    exact F.weaker p q ((cohen_generic_object_ground_mem cover g p).mp ((hm _ _).mp hp)) hq pq
  directed p q hp hq := by
    obtain ⟨r,rF,rp,rq⟩ := F.directed p q
      ((cohen_generic_object_ground_mem cover g p).mp ((hm _ _).mp hp))
      ((cohen_generic_object_ground_mem cover g q).mp ((hm _ _).mp hq))
    exact ⟨r,(hm _ _).mpr ((cohen_generic_object_ground_mem cover g r).mpr rF),rp,rq⟩
  meets D dense := by
    obtain ⟨p,pD,pF⟩ := F.meets D dense
    exact ⟨p,pD,(hm _ _).mpr ((cohen_generic_object_ground_mem cover g p).mpr pF)⟩
  generated x := by
    simpa only [e.apply_symm_apply,Function.comp_apply] using val (e.symm x)

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.generic_raw_name_exists
#print axioms IU16410.CohenRealization.actual_generic_raw_name
#print axioms IU16410.CohenRealization.generic_raw_name_members
#print axioms IU16410.CohenRealization.cohen_generic_quotient_name
#print axioms IU16410.CohenRealization.cohen_generic_object_ground_mem
#print axioms IU16410.CohenRealization.cohen_generic_object_unique
#print axioms IU16410.CohenRealization.cohen_generic_object_bounded
#print axioms IU16410.CohenRealization.cohen_quotient_generic_pair
