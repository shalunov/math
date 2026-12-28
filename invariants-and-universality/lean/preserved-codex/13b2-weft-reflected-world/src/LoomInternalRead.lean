import LoomActualTuple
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

theorem collected (sys : System V P L T D₀ φ ψ)
    (l : Grid V π) (v : Workbook V φ θ P L π k Γ)
    (c : Encodes θ Printed) (d : Encodes ζ Rise.Light)
    (s : Cross.Stage V P L T D₀ Q R a) {A₀ A₁ : V.obj} (m : Mounted s Y X A₀ A₁)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {D t f : (extension M g).obj} (h : Obtained s M g k D t)
    (w : Watcher V ζ π Γ P B)
    (q : Collects (extension M g) ((checkInclusion M g).j V.omegaTwo)
      ((checkInclusion M g).j B) (filterObj M g) f) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ r, Captures E (e.j k) r t ∧ Trimmed E (e.j k) r (E.app f (e.j a)) := by
  intro E e
  obtain ⟨r,p,j⟩ := literal_stem sys l v c d s m M g h
  refine ⟨r,p,fun n => (q.2 _ ((e.mem _ _).mpr s.here) _).trans ?_⟩
  apply and_congr_right
  intro u
  obtain ⟨i,b,rfl⟩ := (digit e n).mp u
  exact (observe_iff M g (fun _ m => g.valid _ m) w s.here b).trans (j _ b)

theorem internal_step {A₀ A₁ W₀ : V.obj} (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s Y X A₀ A₁)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (l : Grid V π) (b : Numbering V W₀ k) (v : Workbook V φ θ P L π k Γ)
    (c : Encodes θ Printed) (d : Encodes ζ Rise.Light) (w : Watcher V ζ π Γ P B)
    {f : (extension M g).obj} (q : Collects (extension M g) ((checkInclusion M g).j V.omegaTwo)
      ((checkInclusion M g).j B) (filterObj M g) f) :
    let E := extension M g
    let e := checkInclusion M g
    let t := E.app f (e.j a)
    (∃ D, Obtained s M g k D t) ∧
    ∀ p x y, V.mem p P → Bank13B2.Prefix V p a x → Bank13B2.Prefix V p (V.succ a) y →
      (y ∈ G ↔ x ∈ G ∧ ∀ u, V.atPair p a u → At V e G ζ π Γ a u t) := by
  intro E e t
  obtain ⟨N,U,F,sh,u⟩ := unpack v sys c s
  obtain ⟨D,t',o,z⟩ := read_step sys s m M g l b sh d
  obtain ⟨r,a',h⟩ := collected sys l v c d s m M g o w q
  obtain ⟨j,A,z₀,i,r₀,y₀,j₀,d₀,w₀,f₀,t₀,p₀⟩ := o
  have t₁ := (q.1.2 _ ((e.mem _ _).mpr s.here)).1
  have eq : r = r₀ := E.laws.ext _ _ fun x => (a' _).trans (p₀ _).symm
  subst r₀
  refine ⟨⟨D,j,A,z₀,i,r,y₀,j₀,d₀,w₀,f₀,t₁,trim (b.up e) a' h⟩,?_⟩
  have blank₀ := (support_test sys g (blank sys.iter)).mpr (by
    rintro _ ⟨_,y⟩
    exact (V.laws.empty_spec _ y).elim)
  intro p x y k₀ pr py
  apply (z _ _ _ k₀ pr py).trans
  refine and_congr_right fun x₀ => forall_congr' fun n => imp_congr_right fun n₀ => ?_
  obtain ⟨v₀,_,_,e₀,a₀⟩ := at_prefix_entry s m g sh A d blank₀ k₀ pr x₀ n₀
  obtain ⟨p',b'⟩ := draw_up j e y₀ l b v₀ e₀ a₀
  exact (draw_iff p' b' t₀).symm.trans ((trim_lookup (b.up e) a' h _).trans
    ((draw_iff p' b' t₁).trans (recast u)))

end IU13B2.Dyadic.InternalTree.Loom
