import Omission1794

/-! Choose faithful codes for actual tuples and tagged faces, independently of ambient cardinal numbering. The original raw implementation is one instance. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1632
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}

structure Coordinates (X : I → Type (u+1)) where
  nodes : Obj.{u}
  ports : Obj.{u}
  site : Tuple X → Obj.{u}
  face : TaggedFace X → Obj.{u}
  node : Enumeration nodes site
  port : Enumeration ports face

namespace Coordinates
variable (c : Coordinates X)

def edges : Obj.{u} := .mk (Tuple X × I) fun p =>
  tag3 (c.site p.1) (Raw.label p.2) (c.face (tag X p.1 p.2))

theorem edge (x : Tuple X) (i : I) (y : Obj.{u}) :
    tag3 (c.site x) (Raw.label i) y ∈ c.edges ↔ y.Equiv (c.face (tag X x i)) := by
  rw [PSet.mem_def]
  constructor
  · rintro ⟨⟨z,j⟩,h⟩
    obtain ⟨e',t⟩ := groundPair_inj h
    obtain ⟨ex,ei⟩ := groundPair_inj e'
    have : x = z := c.node.inj _ _ ex
    have : i = j := Raw.label_inj _ _ ei
    subst z j
    exact t
  · exact fun h => ⟨(x,i),pairSet_congr (.refl _) h⟩

theorem separates [Nontrivial I] {x y : Tuple X}
    (h : ∀ i, (c.face (tag X x i)).Equiv (c.face (tag X y i))) : x = y :=
  face_separator fun i => by rw [c.port.inj _ _ (h i)]

def matchesAt (K F t : Obj.{u}) (x : Tuple X) :=
  ∀ i : I, ∃ b ∈ K, pairSet (c.face (tag X x i)) b ∈ F ∧ pairSet (Raw.label i) b ∈ t

def Runs (s : Spaces.{u}) (K D A F : Obj.{u}) :=
  ∀ x : Tuple X, ∃ t ∈ s.args, ∃ y ∈ s.reals,
    pairSet (c.site x) y ∈ A ∧ c.matchesAt K F t x ∧ pairSet t y ∈ D

def Row (s : Spaces.{u}) (K J W A : Obj.{u}) :=
  ∃ i ∈ J, ∃ D ∈ s.rules, pairSet i D ∈ W ∧ ∃ F ∈ s.assignments, c.Runs s K D A F

def Arrays (s : Spaces.{u}) (K U J : Obj.{u}) :=
  ∃ W ∈ U, SetFunction J s.rules W ∧ ∀ A ∈ s.outputs, c.Row s K J W A

def Families (s : Spaces.{u}) (K U J : Obj.{u}) :=
  ∃ L ∈ s.catalogue, ∃ W ∈ U, SetFunction J L W ∧
    (∀ D ∈ L, ∃ i ∈ J, pairSet i D ∈ W) ∧
    ∀ A ∈ s.outputs, ∃ D ∈ L, ∃ F ∈ s.assignments, c.Runs s K D A F

def raw [Nontrivial I] (X : I → Type (u+1)) : Coordinates X :=
  ⟨keys (sites X),keys (TaggedFace X),fun x => Raw.label (coord X x),Raw.label,
    ⟨fun _ => ⟨all_sites,fun ⟨x,h⟩ => (PSet.Mem.congr_left h).mpr
      ((keys_enum _).inside (coord X x))⟩,fun _ _ => coord_inj⟩,keys_enum _⟩

theorem original_forms [Nontrivial I] (X : I → Type (u+1)) (s : Spaces.{u}) (K U J : Obj.{u}) :
    ((raw X).Arrays s K U J ↔ s.Arrays X K U J) ∧
    ((raw X).Families s K U J ↔ s.Families X K U J) := ⟨Iff.rfl,Iff.rfl⟩

end Coordinates

end IU1794.Extension.Internal.Ordinary.Total
end
