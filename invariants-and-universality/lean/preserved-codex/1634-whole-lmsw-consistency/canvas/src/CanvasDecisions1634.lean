import CanvasLimit1634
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

def settled (g : System V) (r i k q : V.obj) := g.hit i k q ∨ g.barred g.H r i k q

theorem decide_one (hr : V.mem r V.omegaTwo) (hp : (g.cut r).valid p) (i k : V.obj) :
    ∃ q, Refines (g.cut r) q p ∧ g.settled r i k q := by
  by_cases h : ∃ q, Refines (g.cut r) q p ∧ g.hit i k q
  · obtain ⟨_,b,t⟩ := h
    exact ⟨_,b,.inl t⟩
  exact ⟨_,self hp,.inr fun _ y l z => h ⟨_,⟨(g.earlier_iff hr).mp y,hp,l⟩,z⟩⟩

theorem settled_down (s : Strong V p q) (u : g.settled r i k q) : g.settled r i k p := by
  rcases u with ⟨t,m,l,o⟩|u
  · exact .inl ⟨t,m,s.trans l,o⟩
  exact .inr fun _ w t => u _ w (t.trans s)

def answered (g : System V) (r i y p : V.obj) :=
  g.settled r i (g.key r y) p ∧ g.settled r i (g.key y r) p

theorem answerDP (g : System V) (r : V.obj) : Internal3 V (g.answered r) := by
  intro X C i y p u v w
  have s {k : X → V.obj} (a : DF C k) :
      DP C (fun t => g.settled r (i t) (k t) (p t)) := by
    apply DP.either (g.hitDP u a w)
    apply DP.every
    apply DP.imp (g.earlierDP (DF.const _ _) (DF.const _ _) (DF.here _))
    exact (strongDP V (DF.here _) w.up).imp (g.hitDP u.up a.up (DF.here _)).neg
  have l := DF.const C (V.ev g.W r)
  have k := (DF.const _ g.W).ev v
  exact (s (l.ordered k)).both (s (k.ordered l))

theorem decide_family (hr : V.mem r V.omegaTwo) (hp : (g.cut r).valid p)
    (s : V.AtMost S V.omega) :
    ∃ q, Refines (g.cut r) q p ∧ ∀ i y, V.mem i S → V.mem y (vertices V p) → g.answered r i y q := by
  obtain ⟨B,b⟩ := V.cartesian S (vertices V p)
  have size := product_low b (omegaInf V) s hp.1.2.2.1.2
  let D := fun t q => g.answered r (π₀ V t) (π₁ V t) q
  have f : Internal2 V D := fun i j => g.answerDP r (fieldDF V false i) (fieldDF V true i) j
  obtain ⟨q,l,n⟩ := simultaneous (g.coded r) (g.closed r) f size hp (by
    intro t _ x h
    obtain ⟨q,y,m⟩ := decide_one hr h.1 (π₀ V t) (g.key r (π₁ V t))
    obtain ⟨u,w,a⟩ := decide_one hr y.1 (π₀ V t) (g.key (π₁ V t) r)
    exact ⟨u,w.trans y,settled_down w.2.2 m,a⟩)
    (fun _ _ _ _ h x => ⟨settled_down h.2.2 x.1,settled_down h.2.2 x.2⟩)
  refine ⟨q,l,?_⟩
  intro i y hi hy
  have j := n _ ((b _).mpr ⟨_,_,hi,hy,rfl⟩)
  simpa only [D,π₀_pair,π₁_pair] using j

theorem decide_all (hr : V.mem r V.omegaTwo) (hp : (g.cut r).valid p)
    (s : V.AtMost S V.omega) :
    ∃ q, Refines (g.cut r) q p ∧ ∀ i y, V.mem i S → V.mem y (vertices V q) → g.answered r i y q := by
  let D := fun p q => ∀ i y, V.mem i S → V.mem y (vertices V p) → g.answered r i y q
  have f : Internal2 V D := by
    intro X C p q a b
    unfold D
    apply DP.every
    apply DP.every
    apply DP.imp (DP.mem (DF.here _).up (DF.const _ S))
    apply DP.imp (DP.mem (DF.here _) (vtDF V a.up.up))
    exact g.answerDP r (DF.here _).up (DF.here _) b.up.up
  obtain ⟨A,m,h,d,u,n⟩ := walk (g.coded r) f hp (fun _ t => decide_family hr t s)
  obtain ⟨q,v,b,e⟩ := g.limit m h d u
  refine ⟨q,⟨v,hp,b _ h⟩,?_⟩
  intro i y hi hy
  obtain ⟨t,ht,l⟩ := e _ hy
  obtain ⟨_,a,c⟩ := n _ ht
  have j := c _ _ hi l
  exact ⟨settled_down (b _ a) j.1,settled_down (b _ a) j.2⟩
end System
end Canvas
end
end IU1634.Native
