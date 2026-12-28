import FragFixed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

namespace Collapse
variable {l : List Formula} (d : Collapse V H A T f l)
include d

variable {W : Stock V} {u v : V.obj}

theorem tag_fixed (a : V.mem x W.tags) (m : V.mem x A) : V.app f x = x := by
  obtain ⟨i,k,u,v,hi,hk,hu,hv,rfl⟩ := (W.table _).mp a
  unfold tag at m ⊢
  have a := (d.unpack m).2
  have b := (d.unpack a).2
  obtain ⟨c,e⟩ := d.unpack b
  rw [d.ordered m,d.ordered a,d.ordered b,d.digit hi,d.digit hk,d.real hu c,d.real hv e]

theorem stem_fixed (a : V.mem x W.stems) (m : V.mem x A) : V.app f x = x := by
  obtain ⟨b,c⟩ := (W.stemsets _).mp a
  exact d.fixed m (Cross.finite_count c) fun _ r t => d.tag_fixed (W := W) (b _ r) t

theorem hand_fixed (a : V.mem x W.hands) (m : V.mem x A) : V.app f x = x := by
  obtain ⟨b,c⟩ := (W.handsets _).mp a
  exact d.fixed m (Cross.finite_count c) fun _ r t => d.real (b _ r) t

theorem second (a : V.mem x W.Q) (m : V.mem x A) : V.app f x = x := by
  obtain ⟨s,J,b,rfl⟩ := split_stock W a
  obtain ⟨u,v⟩ := d.unpack m
  rw [d.ordered m,d.stem_fixed (W := W) b.1 u,d.hand_fixed (W := W) b.2.1 v]

theorem map_fixed (c : Count V X) (b : V.sub X (C V)) (w : V.Map x X (C V)) (m : V.mem x A) :
    V.app f x = x := by
  obtain ⟨R,r⟩ := V.relate x X (V.env X)
    (fun s => ∃ y, s 0 = V.ordered (s 1) y) (by int16410)
  change V.Rel x X R (fun z i => ∃ y, z = V.ordered i y) at r
  apply d.fixed m (ZFCModel.trans (disjoint_codes r ?_ ?_) c)
  · intro z hz u
    obtain ⟨i,hi,rfl⟩ := w.1 _ hz
    obtain ⟨p,q⟩ := d.unpack u
    rw [d.ordered u,d.real (b _ hi) p,d.real (w.2 _ hi).1 q]
  · intro z hz
    obtain ⟨i,hi,e⟩ := w.1 _ hz
    exact ⟨i,hi,_,e⟩
  rintro _ _ i a e _ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact congrArg (V.ordered i) ((map_at w (x := i) (y := y) a).symm.trans (map_at w e))

theorem assignment (a : Valid V x) (m : V.mem x A) : V.app f x = x := by
  obtain ⟨_,c,b,w⟩ := asMap a
  exact d.map_fixed c b w m

theorem triple (a : Triple W x) (m : V.mem x A) : V.app f x = x := by
  obtain ⟨p,q,hp,hq,_,rfl⟩ := a
  obtain ⟨u,v⟩ := d.unpack m
  rw [d.ordered m,d.assignment hp u,d.second (W := W) hq v]

theorem antichain (a : V.sub X W.Q) (c : Count V X) (m : V.mem X A) : V.app f X = X :=
  d.fixed m c fun _ w t => d.second (W := W) (a _ w) t

theorem stock (W : Stock V) (a : V.mem W.Q A) :
    V.mem x (V.app f W.Q) ↔ V.mem x W.Q ∧ V.mem x A := by
  rw [d.graph.image a]
  constructor
  · rintro ⟨i,m,h,rfl⟩
    rw [d.second (W := W) h m]
    exact ⟨h,m⟩
  exact fun ⟨b,m⟩ => ⟨_,m,b,d.second (W := W) b m⟩
end Collapse

end IU13B2.Dyadic.Fragment
