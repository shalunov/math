import IU13BGrid

/-! A membership-language construction of the triple order using only
the three fixed tables, finite powers and two Separation instances. -/
noncomputable section
namespace IU13B.Tables
open IUActualGroundForcing IU13B.First.Ground IU13B.Internal ZFSet

namespace Syntax
open IUActualGroundForcing.Membership
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "op" => IUActualGroundForcing.Membership.pack

def inspect (z : Tm) (f : Tm → Tm → Tm → Fm) : Fm :=
  exm fun a => exm fun w => exm fun i => exm fun H =>
    both (equal z (triple a w i H)) (f a i H)

def fits (w a x : Tm) : Fm := Ab w fun i => equiv (member i a) (member i x)

def yes (T s t x y : Tm) : Fm :=
  exm fun m => exm fun a => exm fun n => exm fun b =>
    both (member (op (op s t) (op (op m a) (op n b))) T)
      (both (fits m a x) (fits n b y))

def extend (R T p q : Tm) : Fm :=
  inspect p fun a i H => inspect q fun b j J =>
    both (Ab b fun e => member e a) (both (Ab J fun x => member x H)
      (both (member (op i j) R)
        (Ab J fun x => exm fun y => both (member (op x y) b) (yes T i j x y))))

def compare : Formula :=
  (A fun box => A fun D => A fun R => A fun T =>
    IUActualGroundForcing.Membership.separate box fun z =>
      Eb D fun p => Eb D fun q =>
        both (equal z (op p q)) (extend R T p q)) 0

theorem compare_closed : compare.Scoped 0 := by decide
end Syntax

def Inspect (M z : Z) (f : Z → Z → Z → Prop) : Prop :=
  ∃ a ∈ M, ∃ w ∈ M, ∃ i ∈ M, ∃ H ∈ M,
    z = pair a (pair w (pair i H)) ∧ f a i H

def Extends (M R T p q : Z) :=
  Inspect M p fun a i H => Inspect M q fun b j J =>
    (∀ e ∈ b, e ∈ a) ∧ (∀ x ∈ J, x ∈ H) ∧ pair i j ∈ R ∧
    ∀ x ∈ J, ∃ y ∈ M, pair x y ∈ b ∧ Yes M T i j x y

def Compare (M D R T z : Z) :=
  ∃ p ∈ D, ∃ q ∈ D, z = pair p q ∧ Extends M R T p q

variable {M : Z}

theorem inspect_iff (P : InternalForcing M) {p : R}
    (hp : code number p ∈ M) (f : Z → Z → Z → Prop) :
    Inspect M (code number p) f ↔ f (graph p.a) (idOf p.b.s) (holds p.b.H) := by
  constructor
  · rintro ⟨a,_,w,_,i,_,H,_,k,h⟩
    obtain ⟨rfl,k1⟩ := pair_inj.mp k
    obtain ⟨rfl,k2⟩ := pair_inj.mp k1
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k2
    exact h
  · intro k
    obtain ⟨a,b⟩ := parts P hp
    obtain ⟨w,c⟩ := parts P b
    obtain ⟨i,H⟩ := parts P c
    exact ⟨_,a,_,w,_,i,_,H,rfl,k⟩

theorem holds_sub (H J : Finset C) : (∀ x ∈ holds J, x ∈ holds H) ↔ J ⊆ H := by
  constructor
  · exact fun k x hx => (holds_iff _ _).mp (k _ ((holds_iff _ _).mpr hx))
  · intro k z hz
    obtain ⟨x,rfl⟩ := mem_range.mp hz
    exact (holds_iff _ _).mpr (k x.property)

theorem extends_iff (P : InternalForcing M) (hg : grid ∈ M) {p q : R}
    (hp : code number p ∈ M) (hq : code number q ∈ M) :
    Extends M prefixes grid (code number p) (code number q) ↔ p.Ext q := by
  unfold Extends
  rw [inspect_iff P hp,inspect_iff P hq,holds_sub,prefixes_iff]
  constructor
  · rintro ⟨a,b,⟨l,u⟩,d⟩
    refine ⟨graph_ext.mp a,l,b,u,fun n lo hi x hx i k => ?_⟩
    obtain ⟨y,_,m,v⟩ := d _ ((holds_iff _ _).mpr hx)
    obtain ⟨z,w⟩ := mem_range.mp m
    obtain ⟨w₁,rfl⟩ := pair_inj.mp w
    have eq : q.a.val x = some z.val.2 := (tape_inj w₁) ▸ z.property
    have e : q.a.total x = z.val.2 := by rw [Assignment.total,eq]; rfl
    rw [e]
    exact (grid_iff P hg _ _ _ _).mp v n lo hi i k
  · rintro ⟨a,l,b,u,d⟩
    refine ⟨graph_ext.mpr a,b,⟨l,u⟩,?_⟩
    intro z hz
    obtain ⟨x,rfl⟩ := mem_range.mp hz
    have m : q.a.val x.val = some (q.a.total x.val) := by
      cases h : q.a.val x.val with
      | none => exact (q.ok _ x.property h).elim
      | some y => rw [Assignment.total,h]; rfl
    have k := mem_graph.mpr m
    exact ⟨_,(parts P (P.down (parts P hq).1 k)).2,k,
      (grid_iff P hg _ _ _ _).mpr fun n lo hi => d n lo hi _ x.property⟩

theorem order_mem (P : InternalForcing M) (B : ModelsGround M)
    {S : Stock} (hc : carrier number S ∈ M)
    (hr : prefixes ∈ M) (ht : grid ∈ M) (hs : Syntax.compare.Realize M []) :
    order number S ∈ M := by
  let D := carrier number S
  have box := (B.checkFragment P).prod hc hc
  have sep : DecisionFormula.Separate M (prod D D) (Compare M D prefixes grid) :=
    ((IUActualGroundForcing.Membership.realize_iff P (B.base P) _
      Syntax.compare_closed).mp hs) _ box _ hc _ hr _ ht
  obtain ⟨Y,hy,spec⟩ := sep
  have eq : Y = order number S := by
    refine ZFSet.ext fun z => ?_
    constructor
    · intro hz
      obtain ⟨p,a,q,b,rfl,e⟩ := ((spec _ (P.down hy hz)).mp hz).2
      obtain ⟨u,rfl⟩ := mem_range.mp a
      obtain ⟨v,rfl⟩ := mem_range.mp b
      exact (order_iff number u.property v.property).mpr
        ((extends_iff P ht (P.down hc a) (P.down hc b)).mp e)
    · intro hz
      obtain ⟨u,rfl⟩ := mem_range.mp hz
      have a := in_carrier number u.val.1.property
      have b := in_carrier number u.val.2.property
      have k := pair_mem_prod.mpr ⟨a,b⟩
      exact (spec _ (P.down box k)).mpr ⟨k,_,a,_,b,rfl,
        (extends_iff P ht (P.down hc a) (P.down hc b)).mpr u.property⟩
  exact eq ▸ hy

theorem internal_sets {P : InternalForcing M} (A : Assigned P) (B : ModelsGround M)
    (U : SequenceFragment M) (V : ModelsRead M) (fp : FinitePowers M)
    (hn : lengths ∈ M) (hr : prefixes ∈ M) (ht : grid ∈ M)
    (hs : Syntax.collect.Realize M []) (ho : Syntax.compare.Realize M []) :
    carrier number (stock A B U V) ∈ M ∧ order number (stock A B U V) ∈ M := by
  have hc := carrier_mem A B U V fp hn hs
  exact ⟨hc,order_mem P B hc hr ht ho⟩

end IU13B.Tables
