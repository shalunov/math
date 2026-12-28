import WeftWholeLift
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

theorem truncation (it : Iteration V P L T D₀) (c : Cut V P J Q) :
    ∃ U, Iteration V Q L U D₀ := by
  obtain ⟨U,u⟩ := V.cut T (V.env J)
    (fun s => ∃ z y a x, s 0 = V.ordered z y ∧ y = V.ordered a x ∧ V.mem a (s 1)) (by int16410)
  have k (r a x) : V.atPair U r (V.ordered a x) ↔ V.atPair T r (V.ordered a x) ∧ V.mem a J := by
    rw [show V.atPair U r (V.ordered a x) = V.mem (V.ordered r (V.ordered a x)) U from rfl,u]
    refine and_congr_right fun _ => ⟨?_,fun m => ⟨_,_,_,_,rfl,rfl,m⟩⟩
    rintro ⟨_,_,_,_,l,t,y⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    exact y
  refine ⟨U,?_,?_,?_,?_⟩
  · intro p
    rw [c,it.conditions]
    constructor
    · rintro ⟨⟨g,h⟩,w⟩
      refine ⟨g,?_⟩
      intro a x m
      obtain ⟨r,_,s,rfl,l⟩ := h _ _ m
      exact ⟨r,_,s,rfl,(k _ _ _).mpr ⟨l,w _ ⟨_,m⟩⟩⟩
    rintro ⟨g,h⟩
    have w (a x) (m : V.atPair p a x) : allows V T p a x ∧ V.mem a J := by
      obtain ⟨r,_,s,rfl,l⟩ := h _ _ m
      obtain ⟨t,y⟩ := (k _ _ _).mp l
      exact ⟨⟨r,_,s,rfl,t⟩,y⟩
    exact ⟨⟨g,fun _ _ m => (w _ _ m).1⟩,fun _ ⟨_,m⟩ => (w _ _ m).2⟩
  · exact fun _ _ u v => it.order _ _ ((c _).mp u).1 ((c _).mp v).1
  · exact (cut_order it.orderOn c).transitive
  intro x v r s l h j d n y w
  obtain ⟨b,t⟩ := (k _ _ _).mp w
  exact (k _ _ _).mpr ⟨it.strengthen _ _ _ _ l ((c _).mp h).1 ((c _).mp j).1 d n y b,t⟩

theorem smaller_cut (c : Cut V P J Q) (o : V.Ordinal J) (h : V.mem a J) (d : Cut V P a R) :
    Cut V Q a R := fun _ =>
  ⟨fun v => ⟨cut_inside d c (o.1 _ h) _ v,((d _).mp v).2⟩,fun v => (d _).mpr ⟨((c _).mp v.1).1,v.2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
