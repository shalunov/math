import LoomLocal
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

theorem finite_small (o : Basis V U) (h : V.mem J U) (s : FiniteSet V J) : SmallIn V U J := by
  obtain ⟨n,k,f,g,i,j⟩ := s
  have r : V.Map f J V.omega := ⟨g.1,fun _ m => ⟨small k _ (g.2 _ m).1,(g.2 _ m).2⟩⟩
  exact ⟨h,f,o.map h ⟨_,k,f,g,i,j⟩ r (fun _ m => o.nat (r.2 _ m).1),r,i⟩

theorem settle (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (m : V.mem a P) (l : V.mem L U)
    (d : Defeat V V.omega X Q a B s J L) :
    ∃ b, V.mem b P ∧ V.sub a b ∧ V.sub L b := by
  obtain ⟨_,h,rfl⟩ := d.1
  obtain ⟨u,n⟩ := hands_inside r w h
  have e := finite_small o (components o.transitive ((w _).mp h).1).2 n
  have g := d.2.1
  let b := V.sUnion (V.pair a L)
  have left : V.sub a b := fun _ i => (union_iff _ _ _ _).mpr (.inl i)
  have right : V.sub L b := fun _ i => (union_iff _ _ _ _).mpr (.inr i)
  have view : Window V U X := ⟨o,r.points⟩
  have pack : Packet W a s J L := ⟨(stock_pair W _ _).mp ((w _).mp h).2,
    (view.map l).mp g,fun _ i _ j => map_at g (d.2.2.1 _ i _ j)⟩
  obtain ⟨c,v,t⟩ := add_packet (r.ok m) pack
  have k : V.sub b c := fun _ i => ((union_iff _ _ _ _).mp i).elim (v.2.2 _) (t _)
  obtain ⟨x,y,_,⟨D,z,j⟩,dy⟩ := (r.entries _).mp m
  refine ⟨b,(r.entries _).mpr ⟨r.model.merge x l,?_,
    fun _ _ _ i j => v.1.2.1 _ _ _ (k _ i) (k _ j),⟨_,FirstTrace.small_union r.model z e,?_⟩,
    fun _ i e => left _ (dy _ i e)⟩,left,right⟩
  · intro q i
    rcases (union_iff _ _ _ _).mp i with p|p
    · exact y _ p
    obtain ⟨_,a,rfl⟩ := g.1 _ p
    exact ⟨_,_,u _ a,(g.2 _ a).1,rfl⟩
  intro x
  rw [union_iff,j]
  constructor
  · rintro (⟨_,i⟩|i)
    · exact ⟨_,left _ i⟩
    exact ⟨_,right _ (g.2 _ i).2⟩
  rintro ⟨_,i⟩
  exact ((union_iff _ _ _ _).mp i).imp (fun h => ⟨_,h⟩) (fun h => (pair_domain g h).1)

theorem fixed_up (h : Fixed V a B) (l : V.sub a b) : Fixed V b B := by
  intro s J q i e x y
  obtain ⟨_,z⟩ := h _ _ _ i e _ y
  exact ⟨_,l _ z⟩

end IU13B2.Dyadic.InternalTree.Loom
