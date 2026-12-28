import LoomMeet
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

theorem second_directed (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (g : FirstMaster V U X P p F f (V.sUnion F))
    (e : Edges V X Q (V.sUnion F) L) (h : Generic (first V) G) (a : V.sUnion F ∈ G)
    {Y : Set (Ext h).obj} (l : Generic (successor W h) Y)
    (m : x ∈ OnSecond V Q h Y) (n : y ∈ OnSecond V Q h Y) :
    ∃ z, z ∈ OnSecond V Q h Y ∧ V.atPair L z x ∧ V.atPair L z y := by
  obtain ⟨_,d,α,β⟩ := l.directed _ m.2 _ n.2
  obtain ⟨_,v,rfl⟩ := ((emb h).members W.Q _).mp (l.valid _ d)
  have i := ((w _).mp m.1).2
  have j := ((w _).mp n.1).2
  obtain ⟨s,J,hs,rfl⟩ := split_stock W i
  obtain ⟨t,K,ht,rfl⟩ := split_stock W j
  obtain ⟨u,I,hu,rfl⟩ := split_stock W v
  obtain ⟨_,a₁,b₁⟩ := (compare_at W h v i).mp α.2.2
  obtain ⟨_,a₂,b₂⟩ := (compare_at W h v j).mp β.2.2
  obtain ⟨_,z,x₀,y₀⟩ := h.directed _ a₁ _ a₂
  have f₁ := (edge_pair _ _ _ _ _ _ _ _).mp (lower_edge x₀.2.2 b₁)
  have f₂ := (edge_pair _ _ _ _ _ _ _ _).mp (lower_edge y₀.2.2 b₂)
  have eq₀ := fun {x y} => relative_edge o r w g e h a (x := x) (y := y)
  rcases common_prefix W hs ht hu f₁.1 f₂.1 with p|p
  · obtain ⟨_,k,d₁,d₂⟩ := merge_here r w h l n.1 m.1 v d z f₂ f₁ p
    exact ⟨_,k,(eq₀ k.1 m.1).mpr d₂,(eq₀ k.1 n.1).mpr d₁⟩
  obtain ⟨_,k,d₁,d₂⟩ := merge_here r w h l m.1 n.1 v d z f₁ f₂ p
  exact ⟨_,k,(eq₀ k.1 m.1).mpr d₁,(eq₀ k.1 n.1).mpr d₂⟩

def SmallGeneric (V : ZFCModel.{0}) (U Q L v : V.obj) (Y : Set V.obj) :=
  (∀ x ∈ Y, V.mem x Q) ∧ Y.Nonempty ∧
  (∀ x y, x ∈ Y → V.mem y Q → V.atPair L x y → y ∈ Y) ∧
  (∀ x y, x ∈ Y → y ∈ Y → ∃ z ∈ Y, V.atPair L z x ∧ V.atPair L z y) ∧
  ∀ N, V.mem N U → DenseOn V Q L (V.app v N) → ∃ x ∈ Y, V.mem x (V.app v N)

theorem induced_filter (o : CandidateOps V U) (c : CoveredCut V U)
    (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (e : Edges V X Q (V.sUnion F) L)
    (z : Read.Evaluation V U F R u) (h : Generic (first V) G) (a : V.sUnion F ∈ G)
    {Y : Set (Ext h).obj} (l : Generic (successor W h) Y) (i : V.mem x Q)
    (j : (emb h).j x ∈ Y) : SmallGeneric V U Q L u (OnSecond V Q h Y) := by
  have b := o.1.1.1.toBasis
  refine ⟨fun _ k => k.1,⟨x,i,j⟩,fun _ _ k m d =>
    ⟨m,l.weaker _ k.2 _ ((relative_edge b r w g e h a k.1 m).mp d)⟩,
    fun _ _ => second_directed b r w g e h a l,?_⟩
  intro N n d
  obtain ⟨_,y,t⟩ := translate_name o.1.1 r.order q n
  obtain ⟨_,m,k⟩ := on_second_dense o c r w q v s g e h a l y (t _ _ _ g.filter z d.1) d
  exact ⟨_,k,m⟩

end IU13B2.Dyadic.InternalTree.Loom
