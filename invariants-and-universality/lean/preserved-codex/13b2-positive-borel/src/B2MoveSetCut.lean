import B2MoveWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

theorem image_of_set (M : Presentation O) (g : Generic O S) (U : V.obj) :
    ∃ Z : (extension M g).obj, ∀ x, (extension M g).mem x Z ↔
      initialImage M g (fun i => V.mem i U) x := by
  obtain ⟨N,d⟩ := V.cartesian U M.carrier
  refine ⟨g.name N,?_⟩
  intro x
  constructor
  · intro a
    obtain ⟨i,p,_,b,e⟩ := (g.members _ N).mp a
    obtain ⟨j,q,m,_,eq⟩ := (d _).mp b
    exact ⟨_,m,(congrArg g.name (ordered_inj (M := V) eq).1.symm).trans e⟩
  rintro ⟨i,m,rfl⟩
  obtain ⟨p,pG⟩ := g.nonempty
  exact (g.members _ N).mpr ⟨_,p,pG,(d _).mpr
    ⟨i,p,m,(M.valid p).mpr (g.valid _ pG),rfl⟩,rfl⟩

theorem lift_set_cut {U : V.obj}
    (h : classElementary V.mem (fun i => V.mem i U) (sharpLiteralConstructible V B))
    (tr : V.isTrans U) (pc : V.mem M.carrier U) (lc : V.mem M.edges U)
    (g : Generic O S) :
    let E := extension M g
    ∃ Z : E.obj, (∀ x, E.mem x Z ↔ ∃ i, V.mem i U ∧ g.name i = x) ∧
      E.isTrans Z ∧ classElementary E.mem (fun x => E.mem x Z) (sharpMarkedGenericImage M g B) := by
  intro E
  obtain ⟨Z,r⟩ := image_of_set M g U
  have d := image_elementary h pc lc (tr _ pc) g
  refine ⟨Z,r,?_,?_⟩
  · intro x m y b
    exact (r _).mpr (packetValue.down tr ((r _).mp m) b)
  have e : (fun x => E.mem x Z) = initialImage M g (fun i => V.mem i U) :=
    funext fun i => propext (r i)
  erw [e]
  exact d

end IU13B2.Dyadic.InternalTree.Loom
