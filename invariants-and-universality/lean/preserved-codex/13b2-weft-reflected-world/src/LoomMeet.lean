import LoomRestrict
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
variable {J I : V.obj}
theorem merge_step (x : Compare V V.omega (C V) a u I s J)
    (y : Compare V V.omega (C V) a u I t K) (l : V.sub t s) :
    let Y := V.sUnion (V.pair J K)
    Compare V V.omega (C V) a u I s Y ∧ Compare V V.omega (C V) a s Y s J ∧
      Compare V V.omega (C V) a s Y t K := by
  intro Y
  have j : V.sub J Y := fun _ i => (union_iff _ _ _ _).mpr (.inl i)
  have k : V.sub K Y := fun _ i => (union_iff _ _ _ _).mpr (.inr i)
  refine ⟨⟨x.1,fun _ i => ((union_iff _ _ _ _).mp i).elim (x.2.1 _) (y.2.1 _),?_⟩,
    ⟨refl _,j,(shorten x.1 (refl _) x).2.2⟩,l,k,(shorten x.1 l y).2.2⟩
  intro i m
  rcases (union_iff _ _ _ _).mp m with e|e
  · exact x.2.2 _ e
  obtain ⟨_,b,c,n⟩ := y.2.2 _ e
  exact ⟨_,b,c,fun i f h => n _ f (fun ⟨z,w,p⟩ => h ⟨z,w,Out.mono l p⟩)⟩

theorem merge_here (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (h : Generic (first V) G) {Y : Set (Ext h).obj} (l : Generic (successor W h) Y)
    (x : V.mem (V.ordered s J) Q) (y : V.mem (V.ordered t K) Q)
    (v : V.mem (V.ordered u I) W.Q) (d : (emb h).j (V.ordered u I) ∈ Y)
    (m : a ∈ G) (α : Compare V V.omega (C V) a u I s J)
    (β : Compare V V.omega (C V) a u I t K) (b : V.sub t s) :
    ∃ z, z ∈ OnSecond V Q h Y ∧
      Refines (successor W h) ((emb h).j z) ((emb h).j (V.ordered s J)) ∧
      Refines (successor W h) ((emb h).j z) ((emb h).j (V.ordered t K)) := by
  obtain ⟨j,p⟩ := (w _).mp x
  obtain ⟨k,q⟩ := (w _).mp y
  have g := (stock_pair W _ _).mp p
  have z := (stock_pair W _ _).mp q
  have i := components r.model.transitive j
  have st := r.model.ordered i.1 (r.model.merge i.2 (components r.model.transitive k).2)
  have ok := (stock_pair W _ _).mpr
    ⟨g.1,merge_family W.handsets g.2.1 z.2.1,g.2.2⟩
  have side {s J t K} (i : V.mem (V.ordered s J) W.Q) (j : V.mem (V.ordered t K) W.Q)
      (c : Compare V V.omega (C V) a s J t K) :
      Refines (successor W h) ((emb h).j (V.ordered s J)) ((emb h).j (V.ordered t K)) :=
    ⟨((emb h).mem _ _).mpr i,((emb h).mem _ _).mpr j,
      (compare_at W h i j).mpr ⟨_,m,(edge_pair _ _ _ _ _ _ _ _).mpr c⟩⟩
  obtain ⟨f,o,n⟩ := merge_step α β b
  exact ⟨_,⟨(w _).mpr ⟨st,ok⟩,l.weaker _ d _ (side v ok f)⟩,side ok p o,side ok q n⟩

end IU13B2.Dyadic.InternalTree.Loom
