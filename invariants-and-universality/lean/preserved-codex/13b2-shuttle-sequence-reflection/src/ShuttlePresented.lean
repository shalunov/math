import ShuttleIndiscernible
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

variable {O' : IU11121.Forcing.Order E.toSets} {G' : Set E.obj}
variable {M : Presentation O} {M' : Presentation O'} {j₀ : Cross.Elementary V E}

structure SameOrder (M : Presentation O) (M' : Presentation O') (j : Cross.Elementary V E) : Prop where
  carrier : j.j M.carrier = M'.carrier
  edges : j.j M.edges = M'.edges
  all : ∀ y, E.mem y M'.carrier → ∃ x, V.mem x M.carrier ∧ j.j x = y

theorem SameOrder.edge (d : SameOrder M M' j₀) (x y : V.obj) :
    E.atPair M'.edges (j₀.j x) (j₀.j y) ↔ V.atPair M.edges x y := by
  obtain ⟨φ,u⟩ := SyntaxAll.entryF 0 1 2
  let r := push M.edges (push x (V.env y))
  have t := j₀.elementary φ r
  rw [u,u] at t
  rw [←d.edges]
  exact t.symm

theorem SameOrder.valid (d : SameOrder M M' j₀) (x : V.obj) :
    E.mem (j₀.j x) M'.carrier ↔ V.mem x M.carrier := by rw [←d.carrier,j₀.mem]

theorem SameOrder.project (d : SameOrder M M' j₀) (g : Generic O' G') :
    Generic O (j₀.j ⁻¹' G') := by
  have t := to_meets M' g
  apply meets_generic M
  refine ⟨fun _ x => (d.valid _).mp (t.inside _ x),?_,?_,?_,?_⟩
  · obtain ⟨y,k⟩ := t.inhabited
    obtain ⟨x,_,rfl⟩ := d.all _ (t.inside _ k)
    exact ⟨x,k⟩
  · exact fun _ _ x m r => t.weak _ _ x ((d.valid _).mpr m) ((d.edge _ _).mpr r)
  · intro x y u v
    obtain ⟨z,i,h,k⟩ := t.directed _ _ u v
    obtain ⟨_,_,rfl⟩ := d.all _ (t.inside _ i)
    exact ⟨_,i,(d.edge _ _).mp h,(d.edge _ _).mp k⟩
  intro D c
  have a : DenseOn E M'.carrier M'.edges (j₀.j D) := by
    rw [←d.carrier,←d.edges]
    obtain ⟨φ,w⟩ := Rise.denseF 0 1 2
    have r := j₀.elementary φ (push M.carrier (push M.edges (V.env D)))
    rw [w,w] at r
    exact r.mp c
  obtain ⟨y,k,b⟩ := t.meets _ a
  obtain ⟨x,_,rfl⟩ := d.all _ (t.inside _ b)
  exact ⟨x,(j₀.mem _ _).mp k,b⟩

end IU13B2.Dyadic.InternalTree.Loom
