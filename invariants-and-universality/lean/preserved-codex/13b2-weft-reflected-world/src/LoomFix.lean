import LoomStable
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

open Fragment
theorem committed_edge (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (g : FilterOver V U P F) (e : Edges V X Q (V.sUnion F) L)
    (d : Fixed V a B) (m : V.mem a F) (n : V.sub a b) (u : Edges V X Q b T)
    (i : V.mem x Q) (j : V.mem y B) (k : V.sub B Q)
    (z : V.atPair L x y) : V.atPair T x y := by
  obtain ⟨s,J,_,rfl⟩ := split_stock W ((w _).mp i).2
  obtain ⟨t,K,_,rfl⟩ := split_stock W ((w _).mp (k _ j)).2
  obtain ⟨a₀,b₀,h⟩ := (edge_pair _ _ _ _ _ _ _ _).mp ((e.2 _ _ i (k _ j)).mp z)
  refine (u.2 _ _ i (k _ j)).mpr ((edge_pair _ _ _ _ _ _ _ _).mpr ⟨a₀,b₀,?_⟩)
  intro x l
  obtain ⟨_,v,p,c⟩ := h _ l
  obtain ⟨_,q⟩ := d _ _ _ j rfl _ l
  have eq := tape_unique r g (into_union m _ q) p
  exact ⟨_,v,eq ▸ n _ q,c⟩

theorem stable_maximal (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (e : Edges V X Q (V.sUnion F) L)
    (m : V.mem a F) (b : Maximal V Q L B) (d : Fixed V a B)
    (k : ¬ Slice.FailureIn V U V.omega X Q a B)
    (h : FilterOver V U P Y) (j : V.mem a Y) (t : Edges V X Q (V.sUnion Y) T) :
    Maximal V Q T B := by
  refine ⟨b.1,?_,fun _ => stable_cover o r w h t j b.1 k⟩
  rintro x y u v ⟨_,s,l,n⟩
  exact b.2.1 _ _ u v ⟨_,s,committed_edge r w h t d j (into_union m) e s u b.1 l,
    committed_edge r w h t d j (into_union m) e s v b.1 n⟩

def Secures (V : ZFCModel.{0}) (U X P Q a N B : V.obj) :=
  ∀ F R u L, FilterOver V U P F → V.mem a F → Read.Evaluation V U F R u →
    Edges V X Q (V.sUnion F) L → V.app u N = B ∧ Maximal V Q L B

theorem securing (o : CandidateOps V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (e : Edges V X Q (V.sUnion F) L)
    (z : Read.Evaluation V U F R u) (n : V.mem N U) (m : Maximal V Q L (V.app u N)) :
    ∃ a, V.mem a F ∧ V.sub p a ∧ Fixed V a (V.app u N) ∧
      Secures V U X P Q a N (V.app u N) ∧ ¬ Cross.Failure W a (V.app u N) ∧
      Predense W (V.app u N) a := by
  obtain ⟨_,_,t⟩ := named_register o.1 r w q v s n
  obtain ⟨_,i,_,_,y,d,_⟩ := t _ _ _ _ g.filter z e m
  obtain ⟨_,b,k⟩ := fixed_name o.1.1 r.order n g.filter z i.1
  obtain ⟨_,l,j,h⟩ := g.filter.directed _ _ y b
  obtain ⟨_,u₀,j₀,z₀⟩ := g.filter.directed _ _ l g.initial
  have op := o.1.1.1
  obtain ⟨a,v₀,j₁,t₀⟩ := clear op.toBasis r w g e i.1 m o.2 q u₀ (fixed_up d (down j j₀))
  have fx := fixed_up d (down j (down j₀ j₁))
  obtain ⟨_,_,_,_,_,_,_,_,a₀,c⟩ := same_candidate op r v s w (g.filter.sub _ v₀) i.1 m.1
  refine ⟨_,v₀,down z₀ j₁,fx,?_,mt a₀.mp t₀,c t₀⟩
  intro Y B v T a p z t
  exact ⟨k _ _ _ a (a.weaker _ _ p (g.filter.sub _ b) (down h (down j₀ j₁))) z,
    stable_maximal op.toBasis r w e v₀ m fx t₀ a p t⟩

end IU13B2.Dyadic.InternalTree.Loom
