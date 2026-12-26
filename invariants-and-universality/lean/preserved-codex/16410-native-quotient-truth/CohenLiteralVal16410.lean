import CohenValChart16410

/-! Literal internal Cohen valuation using only a faithful membership
presentation and the actual pair and application operations. No
Replacement, Choice, or ZFC of the extension is taken as a premise. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

namespace IU16410.CohenRealization
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}}

structure ValOperations (E : Sets.{0}) : Prop where
  ext : ∀ a b, (∀ x, E.mem x a ↔ E.mem x b) → a = b
  pair_spec : ∀ a b x, E.mem x (E.pair a b) ↔ x = a ∨ x = b
  application : ∀ f x y, E.atPair f x y → (∀ z, E.atPair f x z → z = y) → E.app f x = y

theorem ValOperations.of_zfc {E : Sets.{0}} (laws : E.ZFC) : ValOperations E :=
  ⟨laws.ext,laws.pair_spec,laws.application⟩

theorem ValOperations.ordered_injective {E : Sets.{0}} (law : ValOperations E)
    {a b c d : E.obj} (eq : E.ordered a b = E.ordered c d) : a = c ∧ b = d := by
  have mem : E.mem (E.singleton a) (E.ordered c d) :=
    eq ▸ (law.pair_spec _ _ _).mpr (.inl rfl)
  have ac : a = c := by
    rcases (law.pair_spec _ _ _).mp mem with e|e
    · have cq : E.mem c (E.singleton a) := e.symm ▸ (law.pair_spec _ _ _).mpr (.inl rfl)
      exact (((law.pair_spec _ _ _).mp cq).elim id id).symm
    · have cq : E.mem c (E.singleton a) := e.symm ▸ (law.pair_spec _ _ _).mpr (.inl rfl)
      exact (((law.pair_spec _ _ _).mp cq).elim id id).symm
  subst c
  have aux {i j : E.obj} (h : E.ordered a i = E.ordered a j) : i = a ∨ i = j := by
    have pair : E.mem (E.pair a i) (E.ordered a j) := h ▸ (law.pair_spec _ _ _).mpr (.inr rfl)
    have element : E.mem i (E.pair a i) := (law.pair_spec _ _ _).mpr (.inr rfl)
    rcases (law.pair_spec _ _ _).mp pair with k|k
    · have single : E.mem i (E.singleton a) := k ▸ element
      exact .inl (((law.pair_spec _ _ _).mp single).elim id id)
    · exact (law.pair_spec _ _ _).mp (k ▸ element)
  rcases aux eq with u|u
  · exact ⟨rfl,(aux eq.symm).elim (fun q => u.trans q.symm) Eq.symm⟩
  · exact ⟨rfl,u⟩

private theorem entry_child_in_hull {A s u p : V.obj}
    (tr : V.isTrans A) (hs : V.mem s A) (entry : V.atPair s u p) : V.mem u A := by
  have pair := tr s hs (V.ordered u p) entry
  have single := tr _ pair (V.singleton u) ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact tr _ single u ((V.laws.pair_spec _ _ _).mpr (.inl rfl))

variable {F : GenericFilter V} (g : GenericOnAdd F)
variable {E : Sets.{0}} (e : g.Domain ≃ E.obj)
variable (hm : ∀ a b, E.mem (e a) (e b) ↔ g.mem a b)
include hm

private theorem transferred_mem (z : E.obj) (y : g.Domain) :
    E.mem z (e y) ↔ g.mem (e.symm z) y := by
  rw [← hm, e.apply_symm_apply]

private theorem transferred_ground_members (cover : TransitiveCover V) (z : E.obj) (a : V.obj) :
    E.mem z (e (groundQuotientMap cover g a)) ↔
      ∃ u, V.mem u a ∧ e (groundQuotientMap cover g u) = z := by
  refine (transferred_mem g e hm _ _).trans ((groundQuotientMap_members cover g _ _).trans ?_)
  exact exists_congr (fun u => and_congr_right fun _ => ⟨
    fun h => (congrArg e h).trans (e.apply_symm_apply z),
    fun h => e.injective (h.trans (e.apply_symm_apply z).symm)⟩)

private theorem check_pair_transport (cover : TransitiveCover V) (law : ValOperations E) (a b : V.obj) :
    e (groundQuotientMap cover g (V.pair a b)) =
      E.pair (e (groundQuotientMap cover g a)) (e (groundQuotientMap cover g b)) := by
  apply law.ext
  intro z
  rw [transferred_ground_members g e hm cover,law.pair_spec]
  constructor
  · rintro ⟨u,en,eq⟩
    exact ((V.laws.pair_spec _ _ _).mp en).elim (fun h => .inl (h ▸ eq.symm)) (fun h => .inr (h ▸ eq.symm))
  · rintro (h|h)
    · exact ⟨a,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h.symm⟩
    · exact ⟨b,(V.laws.pair_spec _ _ _).mpr (.inr rfl),h.symm⟩

private theorem check_ordered_transport (cover : TransitiveCover V) (law : ValOperations E)
    (a b : V.obj) :
    e (groundQuotientMap cover g (V.ordered a b)) =
      E.ordered (e (groundQuotientMap cover g a)) (e (groundQuotientMap cover g b)) := by
  unfold Sets.ordered Sets.singleton
  rw [check_pair_transport g e hm cover law,check_pair_transport g e hm cover law,
    check_pair_transport g e hm cover law]

private theorem check_at_pair_transport (cover : TransitiveCover V) (law : ValOperations E)
    (a u p : V.obj) :
    E.atPair (e (groundQuotientMap cover g a))
      (e (groundQuotientMap cover g u)) (e (groundQuotientMap cover g p)) ↔
      V.atPair a u p := by
  unfold Sets.atPair
  rw [← check_ordered_transport g e hm cover law,hm,groundQuotientMap_mem_iff]

private theorem raw_pair_transport (law : ValOperations E) (a b : V.obj) :
    e (g.name (rawPairName V V.empty a b)) = E.pair (e (g.name a)) (e (g.name b)) := by
  apply law.ext
  intro z
  rw [transferred_mem g e hm,raw_pair_name_members,law.pair_spec]
  constructor
  · rintro (q|q)
    · exact .inl ((e.apply_symm_apply z).symm.trans (congrArg e q))
    · exact .inr ((e.apply_symm_apply z).symm.trans (congrArg e q))
  · rintro (q|q)
    · exact .inl (e.injective ((e.apply_symm_apply z).trans q))
    · exact .inr (e.injective ((e.apply_symm_apply z).trans q))

private theorem raw_ordered_transport (law : ValOperations E) (a b : V.obj) :
    e (g.name (rawOrderedName V V.empty a b)) = E.ordered (e (g.name a)) (e (g.name b)) := by
  unfold rawOrderedName Sets.ordered Sets.singleton
  rw [raw_pair_transport g e hm law,raw_pair_transport g e hm law,raw_pair_transport g e hm law]

private theorem transferred_val_range {A b : V.obj} (hb : RawValRange V A b) (z : E.obj) :
    E.mem z (e (g.name b)) ↔ ∃ u, V.mem u A ∧ e (g.name u) = z := by
  refine (transferred_mem g e hm _ _).trans ((raw_val_range_members g hb _).trans ?_)
  exact exists_congr (fun _ => and_congr_right fun _ => ⟨
    fun eq => (congrArg e eq).trans (e.apply_symm_apply z),
    fun eq => e.injective (eq.trans (e.apply_symm_apply z).symm)⟩)

/-- Both directions of the literal realized ordered-graph membership
formula in a faithful presentation; all coordinates are same-filter. -/
theorem transferred_val_graph (cover : TransitiveCover V) (law : ValOperations E)
    {C : CheckChart V} {b : V.obj} (hb : RawValGraph V C b) (z : E.obj) :
    E.mem z (e (g.name b)) ↔ ∃ u, V.mem u C.domain ∧
      z = E.ordered (e (groundQuotientMap cover g u)) (e (g.name u)) := by
  refine (transferred_mem g e hm _ _).trans ((raw_val_graph_members g hb _).trans ?_)
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  constructor
  · intro h
    have eq := (congrArg e h).trans (e.apply_symm_apply z)
    rw [raw_ordered_transport g e hm law, ← groundQuotientMap_agrees cover g C hu] at eq
    exact eq.symm
  · intro h
    apply e.injective
    rw [raw_ordered_transport g e hm law, ← groundQuotientMap_agrees cover g C hu, e.apply_symm_apply]
    exact h.symm

private theorem transported_generic (cover : TransitiveCover V) (z : E.obj) :
    E.mem z (e (cohenGenericObject cover g)) ↔
      ∃ p, F.holds p ∧ e (groundQuotientMap cover g p) = z := by
  refine (transferred_mem g e hm _ _).trans ((cohen_generic_object_members cover g _).trans ?_)
  exact exists_congr (fun _ => and_congr_right fun _ => ⟨
    fun eq => (congrArg e eq).trans (e.apply_symm_apply z),
    fun eq => e.injective (eq.trans (e.apply_symm_apply z).symm)⟩)

private theorem transported_name_members (a : V.obj) (z : E.obj) :
    E.mem z (e (g.name a)) ↔ ∃ u p, F.holds p ∧ V.atPair a u p ∧ e (g.name u) = z := by
  refine (transferred_mem g e hm _ _).trans ((g.members _ a).trans ?_)
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨
    fun eq => (congrArg e eq).trans (e.apply_symm_apply z),
    fun eq => e.injective (eq.trans (e.apply_symm_apply z).symm)⟩

/-- Literal original internal Val, including an actual transitive domain,
actual Map and application, and both recursion directions. No compatible
ZFC model or Val package is needed, just the stated operational laws. -/
theorem cohen_literal_val (cover : TransitiveCover V) (law : ValOperations E) (a : V.obj) :
    E.Val (e (cohenGenericObject cover g)) (e (groundQuotientMap cover g a)) (e (g.name a)) := by
  obtain ⟨A,tr,aA⟩ := cover a
  obtain ⟨C,dC⟩ := check_chart_exists V A tr
  obtain ⟨v,hv⟩ := raw_val_graph_exists V C
  obtain ⟨r,hr⟩ := raw_val_range_exists V A
  let lift := e ∘ groundQuotientMap cover g
  let value := e ∘ g.name
  let d := lift A
  let graph := value v
  let range := value r
  have dom (z) : E.mem z d ↔ ∃ u, V.mem u A ∧ lift u = z :=
    transferred_ground_members g e hm cover z A
  have pairs (z) : E.mem z graph ↔ ∃ u, V.mem u A ∧ z = E.ordered (lift u) (value u) := by
    rw [← dC]
    exact transferred_val_graph g e hm cover law hv z
  have ran (z) : E.mem z range ↔ ∃ u, V.mem u A ∧ value u = z :=
    transferred_val_range g e hm hr z
  have ginj : Function.Injective lift := fun _ _ eq =>
    groundQuotientMap_injective cover g (e.injective eq)
  have entry (u) (hu : V.mem u A) : E.atPair graph (lift u) (value u) :=
    (pairs _).mpr ⟨u,hu,rfl⟩
  have app (u) (hu : V.mem u A) : E.app graph (lift u) = value u := by
    refine law.application _ _ _ (entry u hu) (fun z hz => ?_)
    obtain ⟨w,_,eq⟩ := (pairs _).mp hz
    obtain ⟨ij,iz⟩ := law.ordered_injective eq
    exact iz.trans (congrArg value (ginj ij)).symm
  have trD : E.isTrans d := by
    intro z zd y yz
    obtain ⟨u,hu,rfl⟩ := (dom z).mp zd
    obtain ⟨w,wu,eq⟩ := (transferred_ground_members g e hm cover y u).mp yz
    exact (dom y).mpr ⟨w,tr u hu w wu,eq⟩
  have map : E.Map graph d range := by
    constructor
    · intro z zg
      obtain ⟨u,hu,eq⟩ := (pairs z).mp zg
      exact ⟨lift u,(dom _).mpr ⟨u,hu,rfl⟩,(app u hu).symm ▸ eq⟩
    · intro x xd
      obtain ⟨u,hu,rfl⟩ := (dom x).mp xd
      rw [app u hu]
      exact ⟨(ran _).mpr ⟨u,hu,rfl⟩,entry u hu⟩
  refine ⟨d,graph,range,trD,(dom _).mpr ⟨a,aA,rfl⟩,map,app a aA,?_⟩
  intro x xd y
  obtain ⟨σ,σA,rfl⟩ := (dom x).mp xd
  rw [app σ σA]
  refine (transported_name_members g e hm σ y).trans ⟨?_,?_⟩
  · rintro ⟨u,p,hp,row,eq⟩
    have uA := entry_child_in_hull tr σA row
    exact ⟨lift u,lift p,(dom _).mpr ⟨u,uA,rfl⟩,
      (transported_generic g e hm cover _).mpr ⟨p,hp,rfl⟩,
      (check_at_pair_transport g e hm cover law σ u p).mpr row,(app u uA).trans eq⟩
  · rintro ⟨u,p,ud,pg,row,eq⟩
    obtain ⟨ρ,ρA,rfl⟩ := (dom _).mp ud
    obtain ⟨q,qF,rfl⟩ := (transported_generic g e hm cover p).mp pg
    exact ⟨ρ,q,qF,(check_at_pair_transport g e hm cover law σ ρ q).mp row,
      (app ρ ρA).symm.trans eq⟩

/-- All actual extension objects now have the original internal
valuation of a specific genuine ground name. -/
theorem cohen_literal_val_surjective (cover : TransitiveCover V) (law : ValOperations E) (z : E.obj) :
    ∃ a : V.obj, E.Val (e (cohenGenericObject cover g)) (e (groundQuotientMap cover g a)) z := by
  have rep (x : g.Domain) : ∃ a : V.obj, g.name a = x :=
    Quotient.inductionOn x (fun a => ⟨a,rfl⟩)
  obtain ⟨a,eq⟩ := rep (e.symm z)
  exact ⟨a,((congrArg e eq).trans (e.apply_symm_apply z)) ▸ cohen_literal_val g e hm cover law a⟩

/-- The same exact GenericPair now has actual generated values from
the quotient; only a full ZFC carrier with faithful membership remains
as an independent input to this final structure constructor. -/
noncomputable def cohen_quotient_generic_pair_with_val (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (E : ZFCModel.{0})
    (e : g.Domain ≃ E.obj) (hm : ∀ a b, E.mem (e a) (e b) ↔ g.mem a b) :
    GenericPair.{0} :=
  cohen_quotient_generic_pair cover g E e hm (fun z =>
    cohen_literal_val_surjective g e hm cover (ValOperations.of_zfc E.laws) (e z))

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.ValOperations.ordered_injective
#print axioms IU16410.CohenRealization.transferred_val_graph
#print axioms IU16410.CohenRealization.cohen_literal_val
#print axioms IU16410.CohenRealization.cohen_literal_val_surjective
#print axioms IU16410.CohenRealization.cohen_quotient_generic_pair_with_val
