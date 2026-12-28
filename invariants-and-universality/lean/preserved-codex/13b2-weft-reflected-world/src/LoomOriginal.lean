import LoomEarlier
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


variable {θ ζ : Formula} {Γ : V.obj}

/-- All prefix signals use the one old internal workbook. Input t a
is the code for the actual generic stem at a, without a rate witness. -/
def TupleRead (sys : System V P L T D₀ φ ψ) (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G) (ζ : Formula) (π Γ k : V.obj) :=
  let E := extension M g
  let e := checkInclusion M g
  ∃ t : V.obj → E.obj,
    (∀ a, V.mem a V.omegaTwo → ∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a,
      ∃ N X Y S u, Mounted s N X Y S ∧ Obtained s M g k u (t a)) ∧
    ∀ p, V.mem p P → (p ∈ G ↔ ∀ a x, V.atPair p a x → At V e G ζ π Γ a x (t a))

theorem tuple_read (sys : System V P L T D₀ φ ψ) (d : Grid V π) (b : Numbering V B k)
    (c : Encodes θ Printed) (i : Encodes ζ Rise.Light) (v : Workbook V φ θ P L π k Γ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :
    TupleRead sys M g ζ π Γ k := by
  let E := extension M g
  let e := checkInclusion M g
  have h (a) : ∃ t : E.obj, V.mem a V.omegaTwo →
      (∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a,
        ∃ N X Y S u, Mounted s N X Y S ∧ Obtained s M g k u t) ∧
      ∀ p x y, V.mem p P → Bank13B2.Prefix V p a x → Bank13B2.Prefix V p (V.succ a) y →
        (y ∈ G ↔ x ∈ G ∧ ∀ u, V.atPair p a u → At V e G ζ π Γ a u t) := by
    by_cases j : V.mem a V.omegaTwo
    · obtain ⟨Q,w⟩ := cut_exists V P a
      obtain ⟨R,l⟩ := cut_exists V P (V.succ a)
      obtain ⟨s,N,X,Y,S,m⟩ := mount sys j w l
      obtain ⟨_,_,_,q,r⟩ := unpack v sys c s
      obtain ⟨_,t,u,z⟩ := read_step sys s m M g d b q i
      exact ⟨t,fun _ => ⟨⟨Q,R,s,N,X,Y,S,_,m,u⟩,fun _ _ _ a₀ h₀ y₀ =>
        (z _ _ _ a₀ h₀ y₀).trans (and_congr_right fun _ => forall_congr' fun _ =>
          imp_congr_right fun _ => recast r)⟩⟩
    exact ⟨E.empty,fun l => (j l).elim⟩
  choose t u using h
  refine ⟨t,fun a j => (u a j).1,?_⟩
  intro p m
  obtain ⟨_,_,b₀,w⟩ := sys.iter.supports p m
  constructor
  · intro y a x l
    obtain ⟨z,r⟩ := prefix_exists V p a
    obtain ⟨s,r₀⟩ := prefix_exists V p (V.succ a)
    exact (((u a (b₀ _ ((w _).mp ⟨x,l⟩))).2 _ _ _ m r r₀).mp
      ((support_test sys g m).mp y _ ⟨x,l⟩ _ r₀)).2 _ l
  intro j
  apply (transitions sys M g m).mpr
  intro i₀ v₀ x y l n z
  exact ((u i₀ (b₀ _ ((w _).mp v₀))).2 _ _ _ m l n).mpr ⟨z,j i₀⟩

theorem precompute [Countable V.obj] (sys : System V P L T D₀ φ ψ) :
    ∃ π B k Γ θ ζ, Grid V π ∧ Numbering V B k ∧ Encodes θ Printed ∧ Encodes ζ Rise.Light ∧
      Workbook V φ θ P L π k Γ ∧ ∀ M : Presentation (internalOrder sys.iter.orderOn),
        ∀ {G} (g : Generic (internalOrder sys.iter.orderOn) G), TupleRead sys M g ζ π Γ k := by
  obtain ⟨_,h⟩ := V.cartesian V.omega V.omega
  obtain ⟨π,m,t⟩ := V.omega_square h
  have d : Grid V π := ⟨_,h,m,t⟩
  obtain ⟨B,k,b⟩ := numbering V
  obtain ⟨θ,c⟩ := printed_code
  obtain ⟨ζ,i⟩ := lamp_code
  obtain ⟨Γ,v⟩ := workbook sys c d k
  exact ⟨_,_,_,_,_,_,d,b,c,i,v,fun M _ => tuple_read sys d b c i v M⟩

end IU13B2.Dyadic.InternalTree.Loom
