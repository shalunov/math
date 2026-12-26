import CohenCCCFibres16410
import CohenWeakOrdinals16410

/-! The actual fixed cardinal constants of the same Cohen quotient.
The proof does not instantiate the original expanded model before
showing the constants correct, nor assume general no-new-ordinals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace IU16410.CohenRealization
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}} {F : GenericFilter V}
variable (cover : TransitiveCover V) (g : GenericOnAdd F)

private theorem checked_transitive_reflect {a : V.obj}
    (h : (cohenQuotientSets cover g).isTrans (groundQuotientMap cover g a)) : V.isTrans a := by
  intro x hx y hy
  exact (groundQuotientMap_mem_iff cover g y a).mp
    (h (groundQuotientMap cover g x) ((groundQuotientMap_mem_iff cover g x a).mpr hx)
      (groundQuotientMap cover g y) ((groundQuotientMap_mem_iff cover g y x).mpr hy))

theorem concrete_checked_ordinal_iff (a : V.obj) :
    (cohenQuotientSets cover g).Ordinal (groundQuotientMap cover g a) ↔ V.Ordinal a := by
  refine ⟨fun h => ?_,cohen_checked_ordinal cover g⟩
  refine ⟨checked_transitive_reflect cover g h.1,fun x hx =>
    checked_transitive_reflect cover g (h.2.1 _ ((groundQuotientMap_mem_iff cover g x a).mpr hx)),?_⟩
  intro x y hx hy
  rcases h.2.2 (groundQuotientMap cover g x) (groundQuotientMap cover g y)
      ((groundQuotientMap_mem_iff cover g x a).mpr hx) ((groundQuotientMap_mem_iff cover g y a).mpr hy) with eq|xy|yx
  · exact .inl (groundQuotientMap_injective cover g eq)
  · exact .inr (.inl ((groundQuotientMap_mem_iff cover g x y).mp xy))
  · exact .inr (.inr ((groundQuotientMap_mem_iff cover g y x).mp yx))

/-- Actual ground function graphs lift, with agreement of actual
application in the same quotient carrier. -/
theorem concrete_ground_map_lift {A B f : V.obj} (hf : V.Map f A B) :
    let E := cohenQuotientSets cover g
    let lift := groundQuotientMap cover g
    E.Map (lift f) (lift A) (lift B) ∧
      ∀ u, V.mem u A → E.app (lift f) (lift u) = lift (V.app f u) := by
  let E := cohenQuotientSets cover g
  let lift := groundQuotientMap cover g
  let law := concrete_cohen_val_operations cover g
  have member (x : g.Domain) (a : V.obj) :
      E.mem x (lift a) ↔ ∃ u, V.mem u a ∧ lift u = x := groundQuotientMap_members cover g a x
  have app (u) (hu : V.mem u A) : E.app (lift f) (lift u) = lift (V.app f u) := by
    apply law.application
    · exact (concrete_check_atPair cover g f u (V.app f u)).mpr (hf.2 u hu).2
    · intro z e
      have m : E.mem (E.ordered (lift u) z) (lift f) := e
      obtain ⟨r,rf,eq⟩ := (member _ _).mp m
      obtain ⟨x,_,e⟩ := hf.1 r rf
      have eq' : E.ordered (lift x) (lift (V.app f x)) = E.ordered (lift u) z :=
        (concrete_check_ordered cover g x (V.app f x)).symm.trans ((congrArg lift e).symm.trans eq)
      obtain ⟨uEq,zEq⟩ := law.ordered_injective eq'
      have xu := groundQuotientMap_injective cover g uEq
      exact zEq.symm.trans (congrArg (fun t => lift (V.app f t)) xu)
  refine ⟨⟨?_,?_⟩,app⟩
  · intro z zf
    obtain ⟨r,rf,eq⟩ := (member _ _).mp zf
    obtain ⟨x,xa,e⟩ := hf.1 r rf
    refine ⟨lift x,(member _ _).mpr ⟨x,xa,rfl⟩,?_⟩
    exact eq.symm.trans ((congrArg lift e).trans
      ((concrete_check_ordered cover g x (V.app f x)).trans
        (congrArg (E.ordered (lift x)) (app x xa).symm)))
  · intro x xA
    obtain ⟨u,ua,rfl⟩ := (member _ _).mp xA
    rw [app u ua]
    exact ⟨(member _ _).mpr ⟨_,(hf.2 u ua).1,rfl⟩,
      (concrete_check_atPair cover g f u _).mpr (hf.2 u ua).2⟩

theorem concrete_ground_equinum_lift {A B : V.obj} (equiv : V.Equinum A B) :
    (cohenQuotientSets cover g).Equinum (groundQuotientMap cover g A) (groundQuotientMap cover g B) := by
  let E := cohenQuotientSets cover g
  let lift := groundQuotientMap cover g
  obtain ⟨f,hm,inj,onto⟩ := equiv
  obtain ⟨map,app⟩ := concrete_ground_map_lift cover g hm
  have member (x : g.Domain) (a : V.obj) :
      E.mem x (lift a) ↔ ∃ u, V.mem u a ∧ lift u = x := groundQuotientMap_members cover g a x
  refine ⟨lift f,map,?_ ,?_⟩
  · intro x y xA yA eq
    obtain ⟨u,hu,rfl⟩ := (member _ _).mp xA
    obtain ⟨v,hv,rfl⟩ := (member _ _).mp yA
    rw [app u hu,app v hv] at eq
    exact congrArg lift (inj u v hu hv (groundQuotientMap_injective cover g eq))
  · intro z zB
    obtain ⟨v,hv,rfl⟩ := (member _ _).mp zB
    obtain ⟨u,hu,e⟩ := onto v hv
    exact ⟨lift u,(member _ _).mpr ⟨u,hu,rfl⟩,(app u hu).trans (congrArg lift e)⟩

theorem concrete_ground_card_reflect {a : V.obj}
    (c : (cohenQuotientSets cover g).Card (groundQuotientMap cover g a)) : V.Card a := by
  refine ⟨(concrete_checked_ordinal_iff cover g a).mp c.1,fun x hx e => ?_⟩
  exact c.2 (groundQuotientMap cover g x) ((groundQuotientMap_mem_iff cover g x a).mpr hx)
    (concrete_ground_equinum_lift cover g e)

private theorem ground_small_limit {k a : V.obj}
    (hk : V.Card k) (ωk : V.mem V.omega k) (ak : V.mem a k) :
    ∃ d, V.InfiniteCard d ∧ V.mem d k ∧ V.AtMost a d := by
  obtain ⟨d,dc,ad,le⟩ := initial (ord_mem hk.1 ak)
  have dk := le.elim (fun eq => eq.symm ▸ ak) (fun da => hk.1.1 _ ak _ da)
  rcases V.ord_compare V.omega_ord dc.1 with dw|wd
  · exact ⟨V.omega,⟨V.omega_card,.inl rfl⟩,ωk,ZFCModel.trans (small_of_equinum ad) (sub_bound dw)⟩
  · exact ⟨d,⟨dc,.inr wd⟩,dk,small_of_equinum ad⟩

/-- A ground infinite cardinal strictly above omega cannot collapse in
this actual quotient, by the real ccc countable-possible-value bound. -/
theorem concrete_ground_card_above_omega {k : V.obj} (hk : V.Card k) (ωk : V.mem V.omega k) :
    (cohenQuotientSets cover g).Card (groundQuotientMap cover g k) := by
  refine ⟨cohen_checked_ordinal cover g hk.1,?_⟩
  intro a aK equi
  obtain ⟨x,xk,rfl⟩ := (groundQuotientMap_members cover g k a).mp aK
  obtain ⟨d,di,dk,small⟩ := ground_small_limit hk ωk xk
  obtain ⟨f,hm,_,onto⟩ := equi
  exact smaller hk dk (concrete_onto_ground_bound cover g di small hm onto)

theorem concrete_omega_card :
    (cohenQuotientSets cover g).Card (groundQuotientMap cover g V.omega) :=
  Weak.weak_omega_card (Weak.concrete_fragment cover g)
    (cohen_checked_ordinal cover g V.omega_ord) (concrete_cohen_infinity_field cover g)

theorem concrete_ground_infinite_card_iff (a : V.obj) :
    (cohenQuotientSets cover g).InfiniteCard (groundQuotientMap cover g a) ↔ V.InfiniteCard a := by
  refine ⟨fun h => ⟨concrete_ground_card_reflect cover g h.1,?_⟩,fun h => ?_⟩
  · rcases h.2 with eq|lt
    · exact .inl (groundQuotientMap_injective cover g eq)
    · exact .inr ((groundQuotientMap_mem_iff cover g V.omega a).mp lt)
  · rcases h.2 with eq|lt
    · subst a
      exact ⟨concrete_omega_card cover g,.inl rfl⟩
    · exact ⟨concrete_ground_card_above_omega cover g h.1 lt,
        .inr ((groundQuotientMap_mem_iff cover g V.omega a).mpr lt)⟩

private theorem concrete_lift_next {a b : V.obj}
    (h : V.Next a b) (above : V.mem V.omega b) :
    (cohenQuotientSets cover g).Next (groundQuotientMap cover g a) (groundQuotientMap cover g b) := by
  let E := cohenQuotientSets cover g
  let lift := groundQuotientMap cover g
  refine ⟨concrete_ground_card_above_omega cover g h.1 above,
    (groundQuotientMap_mem_iff cover g _ _).mpr h.2.1,?_⟩
  intro c hc ac
  rcases Weak.weak_compare_ord (Weak.concrete_fragment cover g) (cohen_checked_ordinal cover g h.1.1)
      hc.1 with eq|bc|cb
  · exact .inl eq
  · exact .inr bc
  · obtain ⟨d,_,rfl⟩ := (groundQuotientMap_members cover g b c).mp cb
    rcases h.2.2 d (concrete_ground_card_reflect cover g hc)
      ((groundQuotientMap_mem_iff cover g a d).mp ac) with eq|bd
    · exact .inl (congrArg lift eq)
    · exact .inr ((groundQuotientMap_mem_iff cover g b d).mpr bd)

private theorem concrete_lift_aleph {a k : V.obj} (h : V.IsAleph a k) :
    (cohenQuotientSets cover g).IsAleph (groundQuotientMap cover g a) (groundQuotientMap cover g k) := by
  let E := cohenQuotientSets cover g
  let lift := groundQuotientMap cover g
  obtain ⟨card,f,hf,order,range⟩ := h
  obtain ⟨map,app⟩ := concrete_ground_map_lift cover g hf
  have member (z : g.Domain) (a : V.obj) :
      E.mem z (lift a) ↔ ∃ u, V.mem u a ∧ lift u = z := groundQuotientMap_members cover g a z
  refine ⟨(concrete_ground_infinite_card_iff cover g k).mpr card,lift f,map,?_ ,?_⟩
  · intro i j ia ja
    obtain ⟨u,hu,rfl⟩ := (member i a).mp ia
    obtain ⟨v,hv,rfl⟩ := (member j a).mp ja
    rw [app u hu,app v hv]
    exact (groundQuotientMap_mem_iff cover g u v).trans
      ((order u v hu hv).trans (groundQuotientMap_mem_iff cover g _ _).symm)
  · intro c
    constructor
    · rintro ⟨ck,ic⟩
      obtain ⟨d,dk,rfl⟩ := (member c k).mp ck
      obtain ⟨i,ia,eq⟩ := (range d).mp ⟨dk,(concrete_ground_infinite_card_iff cover g d).mp ic⟩
      exact ⟨lift i,(member _ _).mpr ⟨i,ia,rfl⟩,(app i ia).trans (congrArg lift eq)⟩
    · rintro ⟨i,ia,eq⟩
      obtain ⟨u,ua,rfl⟩ := (member i a).mp ia
      have e := (app u ua).symm.trans eq
      obtain ⟨mk,ic⟩ := (range (V.app f u)).mpr ⟨u,ua,rfl⟩
      exact e ▸ ⟨(member _ _).mpr ⟨_,mk,rfl⟩,
        (concrete_ground_infinite_card_iff cover g _).mpr ic⟩

/-- The exact fixed-cardinal ABI is now populated by the actual same
Cohen quotient, with no cardinal specification assumed. -/
theorem concrete_cardinal_constants_correct :
    CardinalConstantsCorrect (cohenQuotientSets cover g) := by
  have one := V.laws.omegaOne_spec
  have two := V.laws.omegaTwo_spec
  refine ⟨concrete_lift_next cover g one one.2.1,?_ ,concrete_lift_aleph cover g V.laws.K_spec⟩
  exact concrete_lift_next cover g two (two.1.1.1 _ two.2.1 _ one.2.1)

theorem concrete_cohen_full_zfc : (cohenQuotientSets cover g).ZFC :=
  concrete_cohen_zfc_from_constants cover g (concrete_cardinal_constants_correct cover g)

noncomputable def concrete_cohen_full_generic_pair : GenericPair.{0} :=
  concrete_cohen_pair_from_constants cover g (concrete_cardinal_constants_correct cover g)

theorem concrete_full_pair_keeps_filter :
    let E := concrete_cohen_full_generic_pair cover g
    ∀ p : V.obj, F.holds p ↔ E.extension.mem (E.includeGround p) E.generic := by
  let E := concrete_cohen_full_generic_pair cover g
  change ∀ p : V.obj, F.holds p ↔ E.extension.mem (E.includeGround p) E.generic
  intro p
  exact (cohen_generic_object_ground_mem cover g p).symm

theorem concrete_full_pair_relation_names :
    let E := concrete_cohen_full_generic_pair cover g
    ∀ A y, E.extension.sub y (E.includeGround A) →
      ∃ a, ∀ x, E.ground.mem x A →
        (E.extension.mem (E.includeGround x) y ↔
          ∃ p, E.ground.AddCondition p ∧ E.extension.mem (E.includeGround p) E.generic ∧
            E.ground.atPair a x p) := by
  let E := concrete_cohen_full_generic_pair cover g
  change ∀ A y, E.extension.sub y (E.includeGround A) → _
  intro A y _
  obtain ⟨a,ha⟩ := concrete_relation_names cover g A y
  refine ⟨a,fun x hx => (ha x hx).trans ?_⟩
  exact exists_congr fun p => and_congr_right fun _ =>
    and_congr_left fun _ => concrete_full_pair_keeps_filter cover g p

/-- Exactly the produced ground, filter and ordinary relation names
required by the published ExtensionRealization receiver, relative only
to a ground transitive cover. No GCH or external countability is used
in this construction for an already supplied generic. -/
theorem concrete_extension_from_cover (cover : TransitiveCover V) (F : GenericFilter V) :
    ∃ (E : GenericPair.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      ∀ A y, E.extension.sub y (E.includeGround A) →
        ∃ a, ∀ x, E.ground.mem x A →
          (E.extension.mem (E.includeGround x) y ↔
            ∃ p, E.ground.AddCondition p ∧ E.extension.mem (E.includeGround p) E.generic ∧
              E.ground.atPair a x p) := by
  let g := BinaryNames.ordinary_cohen_filter_is_truth_ready cover F
  exact ⟨concrete_cohen_full_generic_pair cover g,rfl,concrete_full_pair_keeps_filter cover g,
    concrete_full_pair_relation_names cover g⟩

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.concrete_ground_map_lift
#print axioms IU16410.CohenRealization.concrete_ground_card_above_omega
#print axioms IU16410.CohenRealization.concrete_omega_card
#print axioms IU16410.CohenRealization.concrete_ground_infinite_card_iff
#print axioms IU16410.CohenRealization.concrete_cardinal_constants_correct
#print axioms IU16410.CohenRealization.concrete_cohen_full_zfc
#print axioms IU16410.CohenRealization.concrete_cohen_full_generic_pair
#print axioms IU16410.CohenRealization.concrete_full_pair_keeps_filter
#print axioms IU16410.CohenRealization.concrete_full_pair_relation_names
#print axioms IU16410.CohenRealization.concrete_extension_from_cover
