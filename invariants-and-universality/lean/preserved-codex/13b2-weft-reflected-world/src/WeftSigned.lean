import WeftPrefixSeries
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

def marks (V : ZFCModel.{0}) (Q₀ R₀ A f : V.obj) (β : Prop) (u p : V.obj) :=
  V.mem p R₀ ∧ ∃ x y v, V.mem x (C V) ∧ V.mem y (C V) ∧
    V.atPair f x u ∧ V.atPair p V.empty v ∧ rootLabel V Q₀ v x y ∧ (V.atPair A x y ↔ β)

def stamp (V : ZFCModel.{0}) (β : Prop) (R A f c z h H u p : V.obj) :=
  V.mem p R ∧ ∃ x y v t b a, V.mem x c ∧ V.mem y c ∧ V.atPair f x u ∧
    V.atPair p z v ∧ V.mem v H ∧ V.atPair h v t ∧ t = V.ordered b a ∧
      V.atPair b x y ∧ (V.atPair A x y ↔ β)

theorem dStamp (V : ZFCModel.{0}) (β : Prop) (R A f c z h H u p : Nat) :
    V.D (fun s => stamp V β (s R) (s A) (s f) (s c) (s z) (s h) (s H) (s u) (s p)) := by
  unfold stamp
  by_cases b : β
  · simp only [iff_true_intro b,iff_true]
    int16410
  simp only [iff_false_intro b,iff_false]
  int16410

theorem marks_graph (V : ZFCModel.{0}) (Q₀ R₀ A f D P : V.obj) (β : Prop) :
    ∃ L, V.Rel D P L (marks V Q₀ R₀ A f β) := by
  obtain ⟨H,t,i⟩ := ground_transitive_cover V R₀
  obtain ⟨_,h,l⟩ := Read.evaluate t Q₀
  have edge (p v) (w : V.mem p R₀) (d : V.atPair p V.empty v) :
      V.mem v H ∧ V.atPair h v (interpret V Q₀ v) := by
    have z := (Fragment.components t (t _ (t _ i _ w) _ d)).2
    have q : V.app h v = interpret V Q₀ v := (interprets V Q₀ v).choose_spec _ _ _ l z
    exact ⟨z,q ▸ (l.map.2 _ z).2⟩
  obtain ⟨L,k⟩ := V.relate D P
    (push R₀ (push A (push f (push (C V) (push V.empty (push h (V.env H)))))))
    (fun s => stamp V β (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (dStamp V β 5 6 7 8 9 10 11 0 1)
  change V.Rel D P L (stamp V β R₀ A f (C V) V.empty h H) at k
  refine ⟨L,k.1,?_⟩
  intro u p m n
  apply (k.2 u p m n).trans
  constructor
  · rintro ⟨j,x,y,v,s,b,a,w,o,r,d,_,g,q,t₀,z⟩
    have eq := (map_at l.map (edge p v j d).2).symm.trans (map_at l.map g)
    exact ⟨j,x,y,v,w,o,r,d,⟨b,a,eq.trans q,t₀⟩,z⟩
  rintro ⟨j,x,y,v,w,o,r,d,⟨b,a,q,t₀⟩,z⟩
  exact ⟨j,x,y,v,_,b,a,w,o,r,d,(edge p v j d).1,(edge p v j d).2,q,t₀,z⟩

end IU13B2.Dyadic.InternalTree.Loom
