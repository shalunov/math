import LoomInternalRead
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
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

variable {W₀ : V.obj}

theorem tuple_inside (sys : System V P L T D₀ φ ψ)
    (l : Grid V π) (b : Numbering V W₀ k) (v : Workbook V φ θ P L π k Γ)
    (c : Encodes θ Printed) (d : Encodes ζ Rise.Light) (w : Watcher V ζ π Γ P B)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {f : (extension M g).obj} (q : Collects (extension M g) ((checkInclusion M g).j V.omegaTwo)
      ((checkInclusion M g).j B) (filterObj M g) f) :
    let E := extension M g
    let e := checkInclusion M g
    let t := fun a => E.app f (e.j a)
    (∀ a, V.mem a V.omegaTwo → ∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a,
      ∃ N X Y S u, Mounted s N X Y S ∧ Obtained s M g k u (t a)) ∧
    ∀ p, V.mem p P → (p ∈ G ↔ ∀ a x, V.atPair p a x → At V e G ζ π Γ a x (t a)) := by
  intro E e t
  have step (a) (a₀ : V.mem a V.omegaTwo) :
      (∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a,
        ∃ N X Y S u, Mounted s N X Y S ∧ Obtained s M g k u (t a)) ∧
      ∀ p x y, V.mem p P → Bank13B2.Prefix V p a x → Bank13B2.Prefix V p (V.succ a) y →
        (y ∈ G ↔ x ∈ G ∧ ∀ u, V.atPair p a u → At V e G ζ π Γ a u (t a)) := by
    obtain ⟨Q,m⟩ := cut_exists V P a
    obtain ⟨R,n⟩ := cut_exists V P (V.succ a)
    obtain ⟨s,_,_,_,_,p⟩ := mount sys a₀ m n
    obtain ⟨⟨_,u⟩,y⟩ := internal_step sys s p M g l b v c d w q
    exact ⟨⟨_,_,s,_,_,_,_,_,p,u⟩,y⟩
  refine ⟨fun a j => (step _ j).1,?_⟩
  intro p m
  obtain ⟨_,_,bound,scope₀⟩ := sys.iter.supports p m
  constructor
  · intro y a x h
    obtain ⟨z,r⟩ := prefix_exists V p a
    obtain ⟨s,r₀⟩ := prefix_exists V p (V.succ a)
    exact (((step a (bound _ ((scope₀ _).mp ⟨x,h⟩))).2 _ _ _ m r r₀).mp
      ((support_test sys g m).mp y _ ⟨x,h⟩ _ r₀)).2 _ h
  intro j
  apply (transitions sys M g m).mpr
  intro i v₀ x y l n z
  exact ((step i (bound _ ((scope₀ _).mp v₀))).2 _ _ _ m l n).mpr ⟨z,j i⟩

end IU13B2.Dyadic.InternalTree.Loom
