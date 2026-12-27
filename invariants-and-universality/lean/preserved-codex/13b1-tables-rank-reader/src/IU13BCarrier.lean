import IU13BTables

/-! Membership of the entire triple carrier by a closed instance of
Separation. The table datum involves only widths and row numbers. -/
noncomputable section
namespace IU13B.Tables
open IUActualGroundForcing IU13B.First.Ground IU13B.Internal ZFSet

def idOf (s : Stem) := digit (number s)
def lengths : Z := range fun s : Stem => pair (width s.len) (idOf s)

def FinitePowers (M : Z) : Prop :=
  ∀ X ∈ M, ∃ F ∈ M, ∀ z : Z, z ∈ F ↔ z ⊆ X ∧ Finite ↥z

namespace Syntax
open IUActualGroundForcing.Membership
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "op" => IUActualGroundForcing.Membership.pack

def triple (a w i H : Tm) := op a (op w (op i H))

def collect : Formula :=
  (A fun box => A fun D => A fun N => A fun F =>
    IUActualGroundForcing.Membership.separate box fun z =>
      Eb D fun a => exm fun w => exm fun i => Eb F fun H =>
      both (equal z (triple a w i H)) (both (member (op w i) N)
        (Ab H fun x => exm fun y => member (op x y) a))) 0

theorem collect_closed : collect.Scoped 0 := by decide
end Syntax

def Collect (M D N F z : Z) : Prop :=
  ∃ a ∈ D, ∃ w ∈ M, ∃ i ∈ M, ∃ H ∈ F,
    z = pair a (pair w (pair i H)) ∧ pair w i ∈ N ∧
    ∀ x ∈ H, ∃ y ∈ M, pair x y ∈ a

variable {M : Z} {P : InternalForcing M} {r F : Z}

theorem finite_holds (H : Finset C) : Finite ↥(holds H) := by
  let f : ↥H → ↥(holds H) := fun x => ⟨_,mem_range.mpr ⟨x,rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨z,hz⟩
  obtain ⟨x,rfl⟩ := mem_range.mp hz
  exact ⟨x,rfl⟩

theorem from_finite (P : InternalForcing M) (hr : r ∈ M)
    (real : ∀ z ∈ M, z ∈ r ↔ z ⊆ omegaSet) {H : Z} (sub : H ⊆ r)
    (fin : Finite ↥H) : ∃ h : Finset C, holds h = H := by
  have f : (tape ⁻¹' (H : Set Z)).Finite :=
    Set.Finite.preimage tape_inj.injOn (Set.finite_coe_iff.mp fin)
  refine ⟨f.toFinset,ZFSet.ext fun z => ?_⟩
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := mem_range.mp h
    exact f.mem_toFinset.mp x.property
  · intro h
    obtain ⟨x,rfl⟩ := subset_tape ((real z (P.down hr (sub h))).mp (sub h))
    exact (holds_iff x _).mpr (f.mem_toFinset.mpr h)

variable (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M) (V : ModelsRead M)

theorem collect_iff (hr : r ∈ M) (real : ∀ z ∈ M, z ∈ r ↔ z ⊆ omegaSet)
    (fin : ∀ z : Z, z ∈ F ↔ z ⊆ r ∧ Finite ↥z) (hn : lengths ∈ M) (z : Z) :
    Collect M P.carrier lengths F z ↔ z ∈ carrier number (stock A B U V) := by
  constructor
  · rintro ⟨a,ha,w,_,i,_,H,hH,rfl,l,dom⟩
    obtain ⟨s,k⟩ := mem_range.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    obtain ⟨h,rfl⟩ := from_finite P hr real ((fin _).mp hH).1 ((fin _).mp hH).2
    obtain ⟨b,rfl⟩ := ((A.carrier _).mp ha).2.2
    have ok (x : C) (hx : x ∈ h) : b.val x ≠ none := by
      obtain ⟨y,_,m⟩ := dom _ ((holds_iff _ _).mpr hx)
      obtain ⟨u,eq⟩ := mem_range.mp m
      have k := tape_inj (pair_inj.mp eq).1
      rw [← k,u.property]
      simp
    exact in_carrier number (p := ⟨b,⟨s,h⟩,ok⟩) ha
  · intro hz
    obtain ⟨p,rfl⟩ := mem_range.mp hz
    have a : graph p.val.a ∈ P.carrier := p.property
    have l : pair (width p.val.b.s.len) (idOf p.val.b.s) ∈ lengths :=
      mem_range.mpr ⟨_,rfl⟩
    obtain ⟨m,n⟩ := parts P (P.down hn l)
    have dom : ∀ x ∈ holds p.val.b.H, ∃ y ∈ M, pair x y ∈ graph p.val.a := by
      intro x hx
      obtain ⟨u,rfl⟩ := mem_range.mp hx
      cases h : p.val.a.val u.val with
      | none => exact (p.val.ok _ u.property h).elim
      | some y =>
        have k := mem_graph.mpr h
        exact ⟨_,(old_pair P ⟨_,a⟩ k).2,k⟩
    refine ⟨_,a,_,m,_,n,holds p.val.b.H,(fin _).mpr ⟨?_,finite_holds _⟩,rfl,l,dom⟩
    intro x hx
    obtain ⟨_,_,k⟩ := dom x hx
    obtain ⟨u,rfl⟩ := mem_range.mp hx
    exact (real _ (old_pair P ⟨_,a⟩ k).1).mpr (tape_subset _)

theorem carrier_mem (fp : FinitePowers M) (hn : lengths ∈ M)
    (hs : Syntax.collect.Realize M []) : carrier number (stock A B U V) ∈ M := by
  obtain ⟨r,hr,real⟩ := (B.base P).internal_power P U.omega_mem
  obtain ⟨F,hF,fin⟩ := fp r hr
  let W := sUnion (sUnion lengths)
  let X := prod P.carrier (prod W (prod W F))
  have base := (B.checkFragment P).toGroundBase
  have w : W ∈ M := base.sUnion (base.sUnion hn)
  have box : X ∈ M := base.prod P.carrier_mem (base.prod w (base.prod w hF))
  have sep : DecisionFormula.Separate M X (Collect M P.carrier lengths F) :=
    ((IUActualGroundForcing.Membership.realize_iff P (B.base P) _
      Syntax.collect_closed).mp hs) X box _ P.carrier_mem _ hn _ hF
  obtain ⟨Y,hy,spec⟩ := sep
  have eq : Y = carrier number (stock A B U V) := by
    refine ZFSet.ext fun z => ?_
    rw [← collect_iff A B U V hr real fin hn]
    constructor
    · exact fun h => ((spec z (P.down hy h)).mp h).2
    · intro h
      have hit : z ∈ X := by
        obtain ⟨a,ha,j,_,i,_,H,hH,rfl,l,_⟩ := h
        have k : ({j,i} : Z) ∈ sUnion lengths :=
          mem_sUnion.mpr ⟨_,l,mem_pair.mpr (.inr rfl)⟩
        have jW : j ∈ W := mem_sUnion.mpr ⟨_,k,mem_pair.mpr (.inl rfl)⟩
        have iW : i ∈ W := mem_sUnion.mpr ⟨_,k,mem_pair.mpr (.inr rfl)⟩
        exact pair_mem_prod.mpr ⟨ha,pair_mem_prod.mpr ⟨jW,pair_mem_prod.mpr ⟨iW,hH⟩⟩⟩
      exact (spec _ (P.down box hit)).mpr ⟨hit,h⟩
  exact eq ▸ hy

end IU13B.Tables
