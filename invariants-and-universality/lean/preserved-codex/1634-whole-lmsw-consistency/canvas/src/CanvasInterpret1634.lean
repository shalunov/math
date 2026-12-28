import CanvasEarly1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
variable {w : V.obj} {u : Generic g.full G} {f : u.Domain}

def shown (V : ZFCModel.{0}) (G : Set V.obj) (i z : V.obj) :=
  ∃ p ∈ G, V.atPair (ink V p) i z

def edge (V : ZFCModel.{0}) (G : Set V.obj) (x y : V.obj) :=
  ∃ p ∈ G, V.atPair (bits V p) x y

def Tag (g : System V) (i x z : V.obj) :=
  V.ev g.W z = x ∧ g.Early i x z

theorem Page.total (a : g.Page u o f i) (hx : V.mem x V.omegaTwo) :
    ∃ z, V.mem z V.omegaTwo ∧ g.Tag i x z ∧ shown V G i z := by
  obtain ⟨r,hr,b⟩ := a.early _ hx
  let D := fun p => ∃ z, V.mem z V.omegaTwo ∧ ¬V.mem z r ∧
    V.ev g.W z = x ∧ V.atPair (ink V p) i z
  have t : DP (singleC V) D := by
    apply DP.some
    apply DP.both
    · slots1634
    apply DP.both
    · slots1634
    exact (DP.eq ((DF.const _ g.W).ev (DF.here _)) (DF.const _ x)).both
      (DP.atPair (inkDF V (DF.input _).up) (DF.const _ i) (DF.here _))
  obtain ⟨p,hp,j|n⟩ := ground_decides (g.coded _) u t
  · obtain ⟨z,hz,e,y,w⟩ := j
    have s : V.sub r z := by
      rcases (inf_two V).1.1.2.2 _ _ hr hz with rfl|m|m
      · exact fun _ h => h
      · exact (ord_mem (inf_two V).1.1 hz).1 _ m
      exact (e m).elim
    exact ⟨_,hz,⟨y,fun _ _ _ h k m _ d => s _ (b _ _ _ h k m _ d)⟩,_,hp,w⟩
  obtain ⟨q,l,m⟩ := reach (u.valid _ hp) a.index hx hr
  exact (n _ l m).elim

theorem Page.cert (a : g.Page u o f i) (hp : p ∈ G) (hr : V.mem r V.omegaTwo)
    (l : g.law g.H r i z w p) (e : ∀ q, Offers V g.F i (g.key z w) q → V.sub (vertices V q) r) :
    V.atPair (bits V p) z w ↔ ∃ t ∈ G, Offers V g.F i (g.key z w) t := by
  obtain ⟨q,hq,m,k⟩ := l
  have v := (g.earlier_iff hr).mp hq
  rcases k with ⟨yes,t,_,b,d⟩|⟨no,k⟩
  · exact iff_of_true yes ⟨_,u.weaker _ hp _ ⟨u.valid _ hp,a.valid _ _ d,m.trans b⟩,d⟩
  refine iff_of_false no ?_
  rintro ⟨t,ht,d⟩
  obtain ⟨s,hs,x,y⟩ := u.directed _ hp _ ht
  obtain ⟨z',ok,_,a'⟩ := g.trim (u.valid _ hs) (ord_mem (inf_two V).1.1 hr).1
  exact k _ ((g.earlier_iff hr).mpr ok) (a' _ (Strong.trans x.2.2 m) v.2.1)
    ⟨_,(g.tiles _).mpr (u.valid _ ht).1,a' _ y.2.2 (e _ d),d⟩

theorem edge_iff (hp : p ∈ G) (u : Generic g.full G)
    (hz : V.mem z (vertices V p)) (hw : V.mem w (vertices V p)) :
    edge V G z w ↔ V.atPair (bits V p) z w := by
  refine ⟨?_,fun h => ⟨_,hp,h⟩⟩
  rintro ⟨q,hq,b⟩
  obtain ⟨t,_,l,k⟩ := u.directed _ hp _ hq
  have m := (u.valid _ hq).1.ed b
  exact (l.2.2.2.2.2 _ _ hz hw).mp ((k.2.2.2.2.2 _ _ m.1 m.2).mpr b)

theorem Page.compare (a : g.Page u o f i)
    (hx : V.mem x V.omegaTwo) (hy : V.mem y V.omegaTwo)
    (tz : g.Tag i x z) (tw : g.Tag i y w) (sz : shown V G i z) (sw : shown V G i w) :
    edge V G z w ↔ (carrier (g.coded V.omegaTwo) u o).atPair f (inc u o x) (inc u o y) := by
  obtain ⟨p,hp,j⟩ := sz
  obtain ⟨q,hq,k⟩ := sw
  obtain ⟨t,ht,l,r⟩ := u.directed _ hp _ hq
  have m := Strong.marked l.2.2 (u.valid _ hp).1 j
  have n := Strong.marked r.2.2 (u.valid _ hq).1 k
  have s := u.valid _ ht
  have hz := (s.1.pt m).2
  have hw := (s.1.pt n).2
  have z' := s.2.1 _ hz
  have w' := s.2.1 _ hw
  have o₂ := (inf_two V).1.1
  have key : g.key z w = V.ordered x y := by rw [Plan.key,tz.1,tw.1]
  rw [edge_iff ht u hz hw,a.reads _ _ hx hy,←key]
  obtain ⟨b,hb,f,d,e⟩ : ∃ b, V.mem b V.omegaTwo ∧ g.law g.H b i z w t ∧
      Face.Within V b z ∧ Face.Within V b w := by
    rcases Face.larger o₂ z' w' with b|b
    · exact ⟨_,z',(s.2.2 _ z' _ _ b m n).1,(V.mem_succ _ _).mpr (.inr rfl),b⟩
    exact ⟨_,w',(s.2.2 _ w' _ _ b n m).2,b,(V.mem_succ _ _).mpr (.inr rfl)⟩
  apply a.cert ht hb f
  intro v hv
  rw [key] at hv
  rcases Face.larger o₂ hx hy with j|j
  · have c := tz.2 x y _ ((V.mem_succ _ _).mpr (.inr rfl)) j hv
    rcases (V.mem_succ _ _).mp d with l|rfl
    · exact fun _ t => (ord_mem o₂ hb).1 _ l _ (c _ t)
    exact c
  have c := tw.2 x y _ j ((V.mem_succ _ _).mpr (.inr rfl)) hv
  rcases (V.mem_succ _ _).mp e with l|rfl
  · exact fun _ t => (ord_mem o₂ hb).1 _ l _ (c _ t)
  exact c
end System
end Canvas
end
end IU1634.Native
