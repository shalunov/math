import LoomSlot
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

variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}

/-- A single family of exact prefix valuations and stem reals tests all
ground conditions. The functions here index actual objects of E, with
no assumption that an externally defined family is a member of E. -/
theorem full_support (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G) (b : Numbering V B k) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ (F t : V.obj → E.obj) (N : V.obj → V.obj),
      (∀ a, V.mem a V.omegaTwo → ∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a,
        (∃ Y U S, Mounted s (N a) Y U S) ∧ Obtained s M g k (F a) (t a) ∧
        (∀ z, E.mem z (F a) ↔ E.mem z (filterObj M g) ∧ E.mem z (e.j Q)) ∧
        Openings E (e.j k) (interpret E (F a) (e.j (N a)))) ∧
      ∀ p, V.mem p P → (p ∈ G ↔ ∀ a u, V.atPair p a u →
        Slot E (F a) (e.j (N a)) (e.j k) (t a) (e.j u)) := by
  intro E e
  have h (a) : ∃ (F t : E.obj) (N : V.obj), V.mem a V.omegaTwo →
      (∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a,
        (∃ Y U S, Mounted s N Y U S) ∧ Obtained s M g k F t ∧
        (∀ z, E.mem z F ↔ E.mem z (filterObj M g) ∧ E.mem z (e.j Q)) ∧
        Openings E (e.j k) (interpret E F (e.j N))) ∧
      ∀ p x y, V.mem p P → Bank13B2.Prefix V p a x → Bank13B2.Prefix V p (V.succ a) y →
        (y ∈ G ↔ x ∈ G ∧ ∀ u, V.atPair p a u → Slot E F (e.j N) (e.j k) t (e.j u)) := by
    by_cases j : V.mem a V.omegaTwo
    · obtain ⟨Q,c⟩ := cut_exists V P a
      obtain ⟨R,d⟩ := cut_exists V P (V.succ a)
      obtain ⟨s,N,Y,U,S,m⟩ := mount sys j c d
      obtain ⟨F,t,o,r,v,u⟩ := exact_slot s m M g b
      exact ⟨F,t,N,fun _ => ⟨⟨Q,R,s,⟨Y,U,S,m⟩,o,r,v⟩,u⟩⟩
    exact ⟨E.empty,E.empty,V.empty,fun l => (j l).elim⟩
  choose F t N u using h
  refine ⟨F,t,N,fun a i => (u a i).1,?_⟩
  intro p m
  obtain ⟨_,_,b₀,v⟩ := sys.iter.supports p m
  constructor
  · intro y a x l
    obtain ⟨z,w⟩ := prefix_exists V p a
    obtain ⟨d,r⟩ := prefix_exists V p (V.succ a)
    exact (((u a (b₀ _ ((v _).mp ⟨x,l⟩))).2 _ _ _ m w r).mp
      ((support_test sys g m).mp y _ ⟨x,l⟩ _ r)).2 _ l
  intro w
  apply (transitions sys M g m).mpr
  intro i j x y l n z
  exact ((u i (b₀ _ ((v _).mp j))).2 _ _ _ m l n).mpr ⟨z,w i⟩

end IU13B2.Dyadic.InternalTree.Loom
