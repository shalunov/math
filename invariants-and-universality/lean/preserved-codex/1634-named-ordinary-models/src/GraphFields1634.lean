import PrefixSigns1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {I X a b c O H q d e r z : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H}

def PartsG (M u q d e r : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, u = pair q x ∧ x = pair y r ∧ y = pair d e

theorem partsG_eq (h : PartsG M z q d e r) : z = GData q d e r := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl⟩ := h
  rfl

include B in
theorem GView.pieces (h : GView C q d e r) : PartsG M (GData q d e r) q d e r := by
  have m := B.space.pairing h.dom h.edges
  exact ⟨_,B.space.pairing m h.entries.1,_,m,rfl,rfl,rfl⟩

inductive FieldG where
  | vertices | edges | signs

def FieldG.read (k : FieldG) (d e r : ZFSet.{u}) :=
  match k with
  | .vertices => d
  | .edges => e
  | .signs => r

def GHas (M : ZFSet.{u}) (k : FieldG) (u z : ZFSet.{u}) :=
  ∃ q ∈ M, ∃ d ∈ M, ∃ e ∈ M, ∃ r ∈ M, PartsG M u q d e r ∧ z ∈ k.read d e r

include B in
theorem graph_field (im : I ∈ M) (xm : X ∈ M) (k : FieldG) :
    relation I X (GHas M k) ∈ M := by
  apply B.rel im xm
  cases k <;> simp only [GHas,FieldG.read,PartsG] <;> internal_def

include B in
theorem GView.field (h : GView C q d e r) (k : FieldG) :
    GHas M k (GData q d e r) z ↔ z ∈ k.read d e r := by
  refine ⟨?_,fun i => ⟨_,h.base_mem,_,h.dom,_,h.edges,_,h.entries.1,h.pieces B,i⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,x,y⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj (partsG_eq x)
  exact y

include B in
theorem join_field (u : DirectedIn C.graph I) (t : Below M I omega)
    (k : FieldG) (x : Ranked M X)
    (size : ∀ q d e r, GView C q d e r → k.read d e r ⊆ X ∧ AtMost M omega (k.read d e r)) :
    ∃ D, AtMost M omega D ∧ D ⊆ X ∧
      ∀ z, z ∈ D ↔ ∃ q d e r, GData q d e r ∈ I ∧ z ∈ k.read d e r := by
  let L := relation I X (GHas M k)
  have lm := graph_field B u.mem x.1 k
  let D := ZFSet.sep (fun z => ∃ i ∈ M, pair i z ∈ L) X
  have dm : D ∈ M := B.sep x.1 (by internal_def)
  have sub : D ⊆ X := fun _ y => (mem_sep.mp y).1
  have s := B.omega_square
  refine ⟨D,⟨dm,s.union B x.1 u.mem lm (Ranked.mul B x (s.rank s.mem (B.idBound s.mem)))
    t ?_ dm sub ?_⟩,sub,?_⟩
  · intro p i
    obtain ⟨q,d,e,r,rfl,h⟩ := graph_view C (u.sub i)
    obtain ⟨a,m,b⟩ := size _ _ _ _ h
    exact ⟨_,m,a,b,fun _ _ j => (h.field B k).mp (rel_mem.mp j).2.2⟩
  · intro z j
    obtain ⟨_,i,_,k⟩ := mem_sep.mp j
    exact ⟨i,(rel_mem.mp k).1,k⟩
  intro z
  constructor
  · intro a
    obtain ⟨_,i,_,y⟩ := mem_sep.mp a
    obtain ⟨m,_,b⟩ := rel_mem.mp y
    obtain ⟨q,d,e,r,rfl,h⟩ := graph_view C (u.sub m)
    exact ⟨_,_,_,_,m,(h.field B k).mp b⟩
  rintro ⟨q,d,e,r,m,b⟩
  obtain ⟨_,_,_,_,eq,h⟩ := graph_view C (u.sub m)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj eq
  have a := (size _ _ _ _ h).1 b
  exact mem_sep.mpr ⟨a,_,B.transitive u.mem m,rel_mem.mpr ⟨m,a,(h.field B k).mpr b⟩⟩

end IU1634.Internal
