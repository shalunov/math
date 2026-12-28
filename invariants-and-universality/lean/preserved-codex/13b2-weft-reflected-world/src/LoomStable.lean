import LoomEquality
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
theorem shorter_common (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (g : FilterOver V U P F)
    (e : Edges V X Q (V.sUnion F) L) (x : V.mem (V.ordered s J) Q)
    (y : V.mem (V.ordered t K) Q) (h : V.sub a (V.sUnion F))
    (d : Compare V V.omega X a s K t K) :
    Bank13B2.common V Q L (V.ordered s J) (V.ordered t K) := by
  obtain ⟨m,u⟩ := (w _).mp x
  obtain ⟨n,v⟩ := (w _).mp y
  have j := (stock_pair W _ _).mp u
  have k := (stock_pair W _ _).mp v
  have i := components r.model.transitive m
  have z := (w _).mpr ⟨r.model.ordered i.1 (r.model.merge i.2 (components r.model.transitive n).2),
    (stock_pair W _ _).mpr ⟨j.1,merge_family W.handsets j.2.1 k.2.1,j.2.2⟩⟩
  refine ⟨_,z,(e.2 _ _ z x).mpr ((edge_pair _ _ _ _ _ _ _ _).mpr
    ⟨refl _,fun _ a => (union_iff _ _ _ _).mpr (.inl a),?_⟩),
    (e.2 _ _ z y).mpr ((edge_pair _ _ _ _ _ _ _ _).mpr
    ⟨d.1,fun _ a => (union_iff _ _ _ _).mpr (.inr a),?_⟩)⟩
  · intro i l
    obtain ⟨_,b,p⟩ := local_tape r g ((hands_inside r w x).1 _ l)
    exact ⟨_,b,p,fun _ _ no v f t => (no ⟨v,f,t⟩).elim⟩
  intro i l
  obtain ⟨_,a,c,f⟩ := d.2.2 _ l
  exact ⟨_,a,h _ c,f⟩

theorem stable_cover (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (g : FilterOver V U P F) (e : Edges V X Q (V.sUnion F) L)
    (m : V.mem a F) (s₀ : V.sub B Q) (k : ¬ Slice.FailureIn V U V.omega X Q a B)
    (n : V.mem x Q) : ∃ y, V.mem y B ∧ Bank13B2.common V Q L x y := by
  obtain ⟨s,J,_,rfl⟩ := split_stock W ((w _).mp n).2
  obtain ⟨i,j⟩ := components o.transitive ((w _).mp n).1
  obtain ⟨l,f⟩ := hands_inside r w n
  obtain ⟨A,z,h,d⟩ := tape_at o r g j l f
  by_contra no
  refine k ⟨_,_,_,i,j,z,⟨_,n,rfl⟩,h,?_,?_⟩
  · intro x v y t
    have b := (h.2 _ v).2
    exact (tape_unique r g (d _ b) (into_union m _ t)) ▸ b
  rintro t K _ u rfl (p|p)
  · exact no ⟨_,u,shorter_common r w g e n (s₀ _ u) (into_union m) p⟩
  obtain ⟨_,b,v,t⟩ := shorter_common r w g e (s₀ _ u) n d p
  exact no ⟨_,u,_,b,t,v⟩

end IU13B2.Dyadic.InternalTree.Loom
