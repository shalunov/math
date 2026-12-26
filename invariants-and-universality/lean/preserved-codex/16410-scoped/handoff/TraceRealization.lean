import CohenGeneric
import InternalCardinals
import FixedCardinal
import CohenNames

/-!
Adapter for the exact ordinary-name consumer of §16.4.12. A model can
only supply the ambient receiver if its old objects have faithful Lean
representatives and every ambient subset is represented internally.
These conditions fail for the countable ground used in relative consistency.
-/
set_option autoImplicit false
set_option warningAsError true
universe u

namespace IU16410
open InvariantsUniversality.CohenSpectrum InvariantsUniversality.OmittedGroup
open Cardinal IU1637Cohen

abbrev Members (M : ZFCModel.{u}) (a : M.obj) := {x : M.obj // M.mem x a}
abbrev P := AddPoset (ℵ₀ : Cardinal.{u}) fixedK.{u}
abbrev KType := Carrier fixedK.{u}
abbrev WType := Carrier (ℵ₀ : Cardinal.{u})

theorem internal_mk {M : ZFCModel.{u}} {a b : M.obj} (he : M.Equinum a b) :
    #(Members M a) = #(Members M b) := by
  obtain ⟨f, hf, hi, ho⟩ := he
  let g : Members M a → Members M b := fun x => ⟨M.app f x.val, (hf.2 x.val x.property).1⟩
  apply Cardinal.mk_congr
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (hi _ _ x.property y.property (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx, e⟩ := ho y.val y.property
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩

/-- Ordinary (non-Boolean) subset names for the internal extension. -/
def OrdinarySubsetNames (E : IU16410.CohenExtension.{u}) : Prop :=
  ∀ A y, E.extension.sub y (E.includeGround A) →
    ∃ a, (∀ z, E.ground.mem z a → ∃ x p, E.ground.mem x A ∧
      E.ground.AddCondition p ∧ z = E.ground.ordered x p) ∧
    ∀ x, E.ground.mem x A →
      (E.extension.mem (E.includeGround x) y ↔ ∃ p, E.ground.AddCondition p ∧
        E.extension.mem (E.includeGround p) E.generic ∧ E.ground.atPair a x p)

/-- Exactly what it means to interpret the ground trace by sets of this
ground, together with fullness for the extension. In particular G is
not an input, and neither is any evaluation of a Boolean name. -/
structure TraceRealization (E : IU16410.CohenExtension.{u}) where
  V : GroundTrace.{u}
  oldP : V.old P
  oldK : V.old KType
  oldω : V.old WType
  code : ∀ {X : Type u}, V.old X → E.ground.obj
  elem : ∀ {X : Type u} (hX : V.old X), X ≃ Members E.ground (code hX)
  K_code : code oldK = E.ground.K
  ω_code : code oldω = E.ground.omega
  P_code : ∀ p, E.ground.mem p (code oldP) ↔ E.ground.AddCondition p
  order : ∀ p q : P, p ≤ q ↔ E.ground.sub (elem oldP q).val (elem oldP p).val
  pair_code : ∀ {X : Type u} (hX : V.old X) (x : X) (p : P),
    (elem (V.prod hX oldP) (x,p)).val =
      E.ground.ordered (elem hX x).val (elem oldP p).val
  old_subsets : ∀ {X : Type u} (hX : V.old X) (s : Set X),
    s ∈ V.subsets X ↔ ∃ a, E.ground.sub a (code hX) ∧
      ∀ x, x ∈ s ↔ E.ground.mem (elem hX x).val a
  old_cardinal : ∀ {X : Type u} (hX : V.old X), ∃ a, E.ground.Card a ∧
    E.ground.Equinum (code hX) a ∧ V.card X = #(Members E.ground a)
  full : ∀ {X : Type u} (hX : V.old X) (s : Set X),
    ∃ y, E.extension.sub y (E.includeGround (code hX)) ∧
      ∀ x, x ∈ s ↔ E.extension.mem (E.includeGround (elem hX x).val) y

namespace TraceRealization
variable {E : IU16410.CohenExtension.{u}} (R : TraceRealization E)

def filterSet : Set P :=
  {p | E.extension.mem (E.includeGround (R.elem R.oldP p).val) E.generic}

theorem preserved {X : Type u} (hx : R.V.old X) : R.V.card X = #X := by
  obtain ⟨a, _, h, eq⟩ := R.old_cardinal hx
  exact eq.trans ((internal_mk h).symm.trans (Cardinal.mk_congr (R.elem hx).symm))

theorem exists_decode {X : Type u} (hx : R.V.old X) {z}
    (hz : E.ground.mem z (R.code hx)) : ∃ x, (R.elem hx x).val = z := by
  obtain ⟨x, eq⟩ := (R.elem hx).surjective ⟨z, hz⟩
  exact ⟨x, congrArg Subtype.val eq⟩

theorem actual {X : Type u} (hx : R.V.old X) {z}
    (hz : E.extension.mem z (E.includeGround (R.code hx))) :
    ∃ x, E.includeGround (R.elem hx x).val = z := by
  obtain ⟨p, hp, rfl⟩ := (E.membership _ _).mp hz
  obtain ⟨x, rfl⟩ := R.exists_decode hx hp
  exact ⟨x, rfl⟩

theorem external_card {X : Type u} (hx : R.V.old X) :
    #X = #(Members E.extension (E.includeGround (R.code hx))) := by
  let f : X → Members E.extension (E.includeGround (R.code hx)) :=
    fun x => ⟨_, (E.membership _ _).mpr ⟨_, (R.elem hx x).property, rfl⟩⟩
  apply Cardinal.mk_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact (R.elem hx).injective (Subtype.ext (E.injective _ _ (congrArg Subtype.val h)))
  · intro z
    obtain ⟨x, eq⟩ := R.actual hx z.property
    exact ⟨x, Subtype.ext eq⟩

theorem external_power {X : Type u} (hx : R.V.old X) :
    #(Set X) = #(Members E.extension (E.extension.power (E.includeGround (R.code hx)))) := by
  let f : Members E.extension (E.extension.power (E.includeGround (R.code hx))) → Set X :=
    fun y => {x | E.extension.mem (E.includeGround (R.elem hx x).val) y.val}
  symm
  apply Cardinal.mk_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    apply E.extension.laws.ext
    intro z
    constructor
    · intro ha
      obtain ⟨x, rfl⟩ := R.actual hx ((E.extension.laws.power_spec _ _).mp a.property z ha)
      exact (Set.ext_iff.mp h x).mp ha
    · intro hb
      obtain ⟨x, rfl⟩ := R.actual hx ((E.extension.laws.power_spec _ _).mp b.property z hb)
      exact (Set.ext_iff.mp h x).mpr hb
  · intro s
    obtain ⟨y, hy, he⟩ := R.full hx s
    exact ⟨⟨y, (E.extension.laws.power_spec _ _).mpr hy⟩, Set.ext fun x => (he x).symm⟩

include R in
theorem continuum : fixedK.{u} = 2 ^ ℵ₀ := by
  have k := R.external_card R.oldK
  have w := R.external_power R.oldω
  rw [R.K_code, (E.preserve E.ccc).K] at k
  rw [R.ω_code, (E.preserve E.ccc).omega] at w
  have he := k.trans ((internal_mk (extension_continuum E)).symm.trans w.symm)
  simpa only [KType, WType, Carrier, mk_ord_toType, mk_set] using he

/- A countable relative-consistency witness cannot be decoded as the
ambient type universe. The gap cannot be removed by a cast. -/
include R in
theorem not_countable : ¬ CountableModel E.ground := by
  rintro ⟨e, he⟩
  have hle : #E.ground.obj ≤ ℵ₀ := by
    let f : ULift.{u} ℕ → E.ground.obj := fun n => e n.down
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨n, rfl⟩ := he y
      exact ⟨⟨n⟩, rfl⟩
    simpa using Cardinal.mk_le_of_surjective hs
  have hk : #KType.{u} ≤ #E.ground.obj :=
    (Cardinal.mk_congr (R.elem R.oldK)).le.trans (mk_subtype_le _)
  rw [KType, Carrier, mk_ord_toType] at hk
  exact (aleph0_lt_aleph_one.trans alephOne_lt_fixedK).not_ge (hk.trans hle)

theorem condition_of_generic {p} (hp : E.extension.mem (E.includeGround p) E.generic) :
    E.ground.AddCondition p := by
  obtain ⟨q, hq, eq⟩ := E.conditions _ hp
  exact E.injective _ _ eq ▸ hq

theorem condition_decode (p) (hp : E.ground.AddCondition p) :
    ∃ q : P, (R.elem R.oldP q).val = p :=
  R.exists_decode R.oldP ((R.P_code p).mpr hp)

theorem nonempty : R.filterSet.Nonempty := by
  obtain ⟨p, hp⟩ := E.inhabited
  obtain ⟨q, eq⟩ := R.condition_decode p (condition_of_generic hp)
  subst p
  exact ⟨q, hp⟩

theorem upward : IsUpperSet R.filterSet := by
  intro p q h hp
  exact E.weaker _ _ hp ((R.P_code _).mp (R.elem R.oldP q).property) ((R.order p q).mp h)

theorem directed : DirectedOn (· ≥ ·) R.filterSet := by
  intro p hp q hq
  obtain ⟨r, hr, hpr, hqr⟩ := E.directed _ _ hp hq
  obtain ⟨s, eq⟩ := R.condition_decode r (condition_of_generic hr)
  subst r
  exact ⟨s, hr, (R.order s p).mpr hpr, (R.order s q).mpr hqr⟩

theorem generic : ∀ D ∈ R.V.subsets P, (∀ p, ∃ q ≤ p, q ∈ D) →
    (D ∩ R.filterSet).Nonempty := by
  intro D hD dense
  obtain ⟨d, hd, hread⟩ := (R.old_subsets R.oldP D).mp hD
  have internal : E.ground.Dense d := by
    refine ⟨fun p h => (R.P_code p).mp (hd p h), ?_⟩
    intro p hp
    obtain ⟨s, rfl⟩ := R.condition_decode p hp
    obtain ⟨q, le, hq⟩ := dense s
    exact ⟨_, (hread q).mp hq, (R.order q s).mp le⟩
  obtain ⟨p, hp, hg⟩ := E.meets d internal
  obtain ⟨q, rfl⟩ := R.condition_decode p (internal.1 _ hp)
  exact ⟨q, (hread q).mpr hp, hg⟩

end TraceRealization
end IU16410

#print axioms IU16410.TraceRealization.continuum
#print axioms IU16410.TraceRealization.not_countable
#print axioms IU16410.TraceRealization.generic
