module
public import LegalBankAssemblyExact
public import DefaultBridgeBankExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)

abbrev Exit := {x : A.points // (A.exit x).isSome}
def exitCode (x : Exit A) : DegreeCode κ := (A.exit x.val).get x.property
theorem exitCode_eq (x : Exit A) : A.exit x.val = some (exitCode A x) :=
  (Option.some_get x.property).symm

abbrev Leaf := Σ x : Exit A, (exitCode A x).value.ord.ToType
abbrev Index := Option (Leaf A)
def X : Index A → Type u
  | none => A.points
  | some _ => BridgePacket.V
def B : Index A → Type u
  | none => A.tags
  | some _ => BridgePacket.B

def localPacket : (i : Index A) → System (X A i) (B A i)
  | none => A.sys
  | some _ => BridgePacket.base

def port : (i : Index A) → Option (X A i)
  | none => none
  | some _ => some BridgePacket.zero

def up : (i : Index A) → Option (Σ j : Index A, {x : X A j // some x ≠ port A j})
  | none => none
  | some x => some ⟨none,⟨x.1.val,by intro h; cases h⟩⟩

def index (i : Index A) : ℕ := if i.isSome then 1 else 0

def complete : Graft (Index A) (X A) (B A) where
  localSys := localPacket A
  port := port A
  up := up A
  index := index A
  proper := by
    intro i j x h
    cases i with
    | none => cases h
    | some i =>
      cases j with
      | none => exact Nat.zero_lt_one
      | some j => cases h
  port_iff := fun i => by cases i <;> rfl

abbrev rootOf (x : A.points) : (complete A).Owned none := ⟨x,by intro h; cases h⟩

def embed : A.sys.Map (complete A).gluedSystem where
  point := (complete A).pointIn none
  tag := ⟨fun t => ⟨none,t⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  mapMem := fun h => ⟨_,h,rfl⟩
  mapEdge := fun h => ((complete A).glued_local_edges_exact none _ _ _).mpr h
  reflectEdge := fun _ _ h => ((complete A).glued_local_edges_exact none _ _ _).mp h

theorem embed_onto : CountablePackets.OntoMembers (embed A) := fun _ => rfl

theorem child_is_leaf {x : A.points} (i : ChildAt (complete A) ⟨none,rootOf A x⟩) :
    ∃ w : Leaf A, i.val = some w ∧ w.1.val = x := by
  obtain ⟨i,h⟩ := i
  cases i with
  | none => cases h
  | some w =>
    exact ⟨w,rfl,congrArg (fun p : (complete A).Owned none => p.val)
      (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2)⟩

theorem no_child_closed {x : A.points} (hx : A.exit x = none) :
    ∀ i : Index A, (complete A).up i ≠ some ⟨none,rootOf A x⟩ := by
  intro i hi
  obtain ⟨w,_,hw⟩ := child_is_leaf A ⟨i,hi⟩
  have he := exitCode_eq A w.1
  rw [hw,hx] at he
  cases he

def childrenEquiv (x : Exit A) :
    (exitCode A x).value.ord.ToType ≃ ChildAt (complete A) ⟨none,rootOf A x.val⟩ := by
  let f (i : (exitCode A x).value.ord.ToType) :
      ChildAt (complete A) ⟨none,rootOf A x.val⟩ := ⟨some ⟨x,i⟩,rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj (congrArg Subtype.val h))).2
  · intro i
    obtain ⟨⟨p,w⟩,he,hp⟩ := child_is_leaf A i
    have h : p = x := Subtype.ext hp
    subst p
    exact ⟨w,Subtype.ext he.symm⟩

theorem degree_at_old (hB : ℵ₀ ≤ b) (x : A.points) :
    valency (complete A).gluedSystem.graph ((embed A).point x) = A.wanted x := by
  rw [show (embed A).point x = ⟨none,rootOf A x⟩ from (complete A).point_owned (rootOf A x)]
  cases hx : A.exit x with
  | none =>
    have hh := closed_degree_exact (complete A) ⟨none,rootOf A x⟩ (no_child_closed A hx)
    exact hh.trans (show valency A.sys.graph x = A.wanted x by simp [Packet.wanted,hx])
  | some d =>
    let p : Exit A := ⟨x,by rw [hx]; rfl⟩
    have hD : exitCode A p = d := Option.some.inj ((exitCode_eq A p).symm.trans hx)
    have hq := A.exitAbove x d hx
    have hC : Cardinal.mk (ChildAt (complete A) ⟨none,rootOf A x⟩) = d.value :=
      (Cardinal.mk_congr (childrenEquiv A p)).symm.trans ((Cardinal.mk_ord_toType _).trans
        (congrArg DegreeCode.value hD))
    refine (exit_degree_exact (complete A) ⟨none,rootOf A x⟩ d.value (hB.trans hq)
      (A.point_bound.trans hq) hC ?_ ?_).trans ?_
    · intro i
      obtain ⟨w,he,_⟩ := child_is_leaf A i
      rw [he]
      exact BridgePacket.base_size.trans_le ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans (hB.trans hq))
    · intro i
      obtain ⟨w,he,_⟩ := child_is_leaf A i
      have hh (i : Index A) (h : i = some w) :
          ∃ z : X A i, some z = port A i ∧ ∃ y : X A i, (localPacket A i).graph.Adj z y := by
        subst i
        refine ⟨BridgePacket.zero,rfl,BridgePacket.one,?_⟩
        change BridgePacket.base.graph.Adj BridgePacket.zero BridgePacket.one
        rw [BridgePacket.base_graph]
        decide
      exact hh i.val he
    · simp [Packet.wanted,hx]

theorem whole_at_old_closed {x : A.points} (hx : A.exit x = none) :
    FillsStar A.sys.graph (complete A).gluedSystem.graph (embed A).point x :=
  (complete A).closed_owned_star (rootOf A x) (no_child_closed A hx)

#print axioms complete
#print axioms degree_at_old
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
