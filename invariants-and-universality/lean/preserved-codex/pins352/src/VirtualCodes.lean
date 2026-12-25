import Growth

open Set Filter Function Cardinal EastonGround
open InvariantsUniversality.HomogeneousHost
open scoped Classical
namespace Pins
noncomputable section
universe u x
variable {X : Type x} [MeasurableSpace X] {F : Setoid X}

/-- The original bit names on arbitrary nonempty forcing preorders.
HostTest uses the two canonical maps to the regular opens of the product. -/
structure Raw (C : HostBorelCoding X) (F : Setoid X) where
  P : Type u
  [ord : Preorder P]
  [ne : Nonempty P]
  V : ℕ → ℕ → PosetRO P
  valid : ForcesBorel V (C.code '' univ)
  stable : HostTest C F V V

attribute [instance] Raw.ord Raw.ne

variable (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
variable {C : HostBorelCoding X}

def Raw.read (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) (a : Raw.{u,x} C F) :
    Virtual.{u,x} F where
  P := a.P
  t := fun z => C.back (eval a.V z)
  name := (name_eval a.V).comp C.backBorel
  stable := (forces_pair_iff a.V a.V C mF).mp a.stable

theorem raw_test (a b : Raw.{u,x} C F) :
    HostTest C F a.V b.V ↔ Eqv F (a.read mF).t (b.read mF).t :=
  forces_pair_iff a.V b.V C mF

/-- A literal representative can always be taken on the very same preorder. -/
theorem same_forcing (C : HostBorelCoding X) (a : Virtual.{u,x} F) :
    ∃ b : Raw.{u,x} C F, #b.P = #a.P ∧ Eqv F a.t (b.read mF).t := by
  obtain ⟨V,hv,eq⟩ := a.name.coding C
  have stable := (hostTest_iff C F mF eq eq).mpr a.stable
  let b : Raw.{u,x} C F := ⟨a.P,V,hv,stable⟩
  refine ⟨b,rfl,?_⟩
  filter_upwards [a.stable,gen_snd.eventually eq] with z hz he
  change F.r (a.t z.fst) (C.back (eval V z.snd))
  rw [← he]
  exact hz

def rawSetoid (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (C : HostBorelCoding X) : Setoid (Raw.{u,x} C F) where
  r a b := HostTest C F a.V b.V
  iseqv := by
    refine ⟨fun a => a.stable,?_,?_⟩
    · intro a b e
      exact (raw_test mF b a).mpr ((raw_test mF a b).mp e).flip
    · intro a b c h k
      exact (raw_test mF a c).mpr
        (virtual_trans mF ((raw_test mF a b).mp h) ((raw_test mF b c).mp k))

/-- The number computed from the catalogue is precisely the size
of the quotient of all stable Gregory names, for every coding. -/
theorem raw_cardinality [StandardBorelSpace X] (C : HostBorelCoding X) :
    Cardinal.lift.{u+1} (vCard.{u,x} F) =
      Cardinal.lift.{u} #(Quotient (rawSetoid.{u,x} mF C)) := by
  obtain ⟨c⟩ := has_catalogue.{u,x} mF
  choose r sz eq using fun i => same_forcing mF C (c.rep i)
  let f (i : c.I) := Quotient.mk (rawSetoid mF C) (r i)
  have inj : Injective f := by
    intro i j e
    have h := (raw_test mF (r i) (r j)).mp (Quotient.exact e)
    exact c.sep _ _ (virtual_trans mF (eq i) (virtual_trans mF h (eq j).flip))
  have onto : Surjective f := by
    intro q
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    obtain ⟨i,hi⟩ := c.total (a.read mF)
    exact ⟨i,Quotient.sound ((raw_test mF (r i) a).mpr (virtual_trans mF hi (eq i)).flip)⟩
  rw [c.v_eq mF]
  exact Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofBijective f ⟨inj,onto⟩⟩

include mF
theorem raw_strict [StandardBorelSpace X] (κ : Cardinal.{u}) :
    StrictBound κ F ↔ ∀ (C : HostBorelCoding X) (a : Raw.{u,x} C F),
      ∃ b : Raw.{u,x} C F, #b.P < κ ∧ HostTest C F a.V b.V := by
  constructor
  · intro h C a
    obtain ⟨s,lt,e⟩ := h (a.read mF)
    obtain ⟨b,sz,f⟩ := same_forcing mF C s
    exact ⟨b,sz.trans_lt lt,(raw_test mF a b).mpr (virtual_trans mF e f)⟩
  · intro h a
    let _ : Nonempty X := ⟨a.t ⟨fun _ => Classical.choice a.ne,fun _ _ _ => le_rfl⟩⟩
    let D := HostBorelCoding.make X
    obtain ⟨s,_,e⟩ := same_forcing mF D a
    obtain ⟨b,lt,f⟩ := h D s
    exact ⟨b.read mF,lt,virtual_trans mF e ((raw_test mF s b).mp f)⟩

/-- The upper bound covers all Gregory names. In each Borel coding,
one stable name requires all the labels in every equivalent presentation. -/
theorem raw_sharp [StandardBorelSpace X] (hv : ℵ₀ ≤ vCard.{u,x} F) :
    BoundOn (vCard.{u,x} F) (jump F) univ ∧
    ∀ C : HostBorelCoding (ℕ → X), ∃ a : Raw.{u,x} C (jump F),
      ∀ b : Raw.{u,x} C (jump F), HostTest C (jump F) a.V b.V →
        vCard.{u,x} F ≤ max ℵ₀ (#b.P) := by
  obtain ⟨_,up,z,hz⟩ := jump_bounds mF hv
  refine ⟨(supports_iff_host _ _ (meas_jump F mF)).mp up,?_⟩
  intro D
  obtain ⟨a,_,ha⟩ := same_forcing (meas_jump F mF) D z
  exact ⟨a,fun b h => hz (b.read (meas_jump F mF))
    (virtual_trans (meas_jump F mF) ha ((raw_test (meas_jump F mF) a b).mp h))⟩

end
end Pins
#check Pins.raw_cardinality
#check Pins.raw_strict
#check Pins.raw_sharp
#print axioms Pins.raw_test
#print axioms Pins.same_forcing
#print axioms Pins.raw_cardinality
#print axioms Pins.raw_strict
#print axioms Pins.raw_sharp
