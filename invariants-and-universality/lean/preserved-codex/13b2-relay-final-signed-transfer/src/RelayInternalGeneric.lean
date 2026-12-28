import RelayInternalChain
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem make_local_filter (o : OrderOn V P L) (c : Collapse V X A U f l)
    (d : findsDense V A) (m : V.mem L A) (b : V.mem p A) (k : V.mem p P) :
    ∃ G, LocalFilter V P L A G ∧ p ∈ G ∧ ∃ B, Visible (diagonal V) B (ownFilter V A f G) := by
  obtain ⟨S,s⟩ := V.cut A (V.env P) (fun r => V.mem (r 0) (r 1)) (D.atom V 0 1)
  change ∀ x, V.mem x S ↔ V.mem x A ∧ V.mem x P at s
  obtain ⟨w,r,y⟩ := c.hull.roster
  obtain ⟨g,t,z,e⟩ := make_walk d o m r s ((s _).mpr ⟨b,k⟩)
  have sub : V.sub S P := fun _ i => ((s _).mp i).2
  let G := walkFilter V S L g
  have row (i) (j : V.mem i V.omega) : V.app g i ∈ G :=
    ⟨(t.2 _ j).1,i,j,o.refl _ (sub _ (t.2 _ j).1)⟩
  have inside (x) (j : x ∈ G) := (s x).mp j.1
  have hp : p ∈ G := z ▸ row _ V.laws.infinity.1.1
  refine ⟨G,⟨inside,⟨p,hp⟩,?_,?_,?_⟩,hp,own_filter_object c _ (walk_visible S L t A)⟩
  · rintro x ⟨i,j,n,l⟩ y a₀ y₀ v
    exact ⟨(s _).mpr ⟨a₀,y₀⟩,j,n,o.transitive _ _ _ (sub _ (t.2 _ n).1) (sub _ i) y₀ l v⟩
  · rintro x ⟨i,j,n,l⟩ y ⟨i',j',n',l'⟩
    have later := fun {a b} (u : V.mem b V.omega) (v : V.mem a b) =>
      walk_later o t sub (fun _ w => (e _ w).1) u v
    rcases V.omega_ord.2.2 _ _ n n' with rfl|u|u
    · exact ⟨_,row _ n,l,l'⟩
    · exact ⟨_,row _ n',o.transitive _ _ _ (sub _ (t.2 _ n').1) (sub _ (t.2 _ n).1)
        (sub _ i) (later n' u) l,l'⟩
    exact ⟨_,row _ n,l,o.transitive _ _ _ (sub _ (t.2 _ n).1) (sub _ (t.2 _ n').1)
      (sub _ i') (later n u) l'⟩
  intro D j a
  obtain ⟨i,u,rfl⟩ := y D j
  have l := row _ (V.laws.infinity.1.2 _ u)
  exact ⟨_,l,(inside _ l).1,(e _ u).2 a⟩

end IU13B2.Dyadic.InternalTree.Loom
