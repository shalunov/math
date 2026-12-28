import LoomDenseWide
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
variable {J : V.obj}

theorem relative_edge (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (g : FirstMaster V U X P p F f (V.sUnion F))
    (e : Edges V X Q (V.sUnion F) L) (h : Generic (first V) G) (a : V.sUnion F ∈ G)
    (m : V.mem x Q) (n : V.mem y Q) :
    V.atPair L x y ↔ Refines (successor W h) ((emb h).j x) ((emb h).j y) := by
  have i := ((w _).mp m).2
  have j := ((w _).mp n).2
  obtain ⟨s,J,_,rfl⟩ := split_stock W i
  obtain ⟨t,K,_,rfl⟩ := split_stock W j
  constructor
  · intro z
    exact ⟨((emb h).mem _ _).mpr i,((emb h).mem _ _).mpr j,
      (compare_at W h i j).mpr ⟨_,a,(edge_pair _ _ _ _ _ _ _ _).mpr (broaden o r w e m n z)⟩⟩
  intro z
  obtain ⟨v,b,d⟩ := (compare_at W h i j).mp z.2.2
  have k := change_labels h b a (refl _) (fun x l =>
    (g.domain _).mpr ((hands_inside r w n).1 x l)) ((edge_pair _ _ _ _ _ _ _ _).mp d)
  have view : Window V U X := ⟨o,r.points⟩
  have tr := o.transitive
  have s₀ := (components tr ((w _).mp m).1).1
  have t₀ := (components tr ((w _).mp n).1).1
  refine (e.2 _ _ m n).mpr ((edge_pair _ _ _ _ _ _ _ _).mpr ⟨k.1,k.2.1,?_⟩)
  intro x l
  obtain ⟨y,u,b₀,x₀⟩ := k.2.2 _ l
  obtain ⟨_,c,y₀⟩ := local_tape r g.filter ((hands_inside r w n).1 x l)
  exact ⟨y,(g.master.valid.2.1 _ _ _ y₀ b₀) ▸ c,b₀,(view.tests s₀ t₀).mpr x₀⟩

def OnSecond (V : ZFCModel.{0}) {G : Set V.obj} (Q : V.obj) (h : Generic (first V) G)
    (Y : Set (Ext h).obj) : Set V.obj :=
  {x | V.mem x Q ∧ (emb h).j x ∈ Y}

theorem on_second_dense (o : CandidateOps V U) (c : CoveredCut V U)
    (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (e : Edges V X Q (V.sUnion F) L)
    (h : Generic (first V) G) (a : V.sUnion F ∈ G) {Y : Set (Ext h).obj}
    (l : Generic (successor W h) Y)
    (n : V.mem N U) (t : ReadsTable V Q N F D) (m : DenseOn V Q L D) :
    ∃ x, V.mem x D ∧ x ∈ OnSecond V Q h Y := by
  obtain ⟨_,_,i,j⟩ := dense_wide o c r w q v s g e n t m
  obtain ⟨_,name⟩ := edge_name W
  obtain ⟨_,u,z⟩ := meet_predense (secondPresentation W name h) l (j h a)
  obtain ⟨_,k,rfl⟩ := ((emb h).members _ _).mp u
  exact ⟨_,i _ k,m.1 _ (i _ k),z⟩

end IU13B2.Dyadic.InternalTree.Loom
