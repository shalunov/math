import CanvasDecisions1634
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

theorem never {x : V.obj} : ¬V.mem x x := by
  have m := (V.singleton_iff_mem x x).mpr rfl
  obtain ⟨z,h,n⟩ := V.laws.foundation _ (nonempty_set m)
  rw [(V.singleton_iff_mem _ _).mp h] at n
  exact fun u => n x u m

theorem hit_up (h : g.hit i k q) (t : Strong V p q) : g.hit i k p := by
  obtain ⟨_,w,m,u⟩ := h
  exact ⟨_,w,t.trans m,u⟩

theorem vote {b : Prop} (hr : V.mem r V.omegaTwo) (h : (g.cut r).valid p)
    (w : g.test g.H r i k q b)
    (j : ∀ t, (g.cut r).valid t → Strong V q t → Strong V p t) :
    g.hit i k p ↔ b := by
  obtain ⟨t,a,l,o|o⟩ := w
  · exact ⟨fun _ => o.1,fun _ => hit_up o.2 (j _ ((g.earlier_iff hr).mp a) l)⟩
  exact ⟨fun u => (o.2 _ ((g.earlier_iff hr).mpr h) (j _ ((g.earlier_iff hr).mp a) l) u).elim,
    fun b => (o.1 b).elim⟩

theorem decided (hr : V.mem r V.omegaTwo) (hp : (g.cut r).valid p)
    (s : V.AtMost S V.omega) :
    ∃ q, Refines (g.cut r) q p ∧ ∀ i y, V.mem i S → (V.mem y (vertices V q) ∨ y = r) →
      g.answered r i y q := by
  have f : Internal2 V (fun i q => g.settled r i (g.key r r) q) := by
    intro X C i q u w
    apply DP.either (g.hitDP u (DF.const _ _) w)
    apply DP.every
    apply DP.imp (g.earlierDP (DF.const _ _) (DF.const _ _) (DF.here _))
    exact (strongDP V (DF.here _) w.up).imp (g.hitDP u.up (DF.const _ _) (DF.here _)).neg
  obtain ⟨t,l,m⟩ := simultaneous (D:=fun i q => g.settled r i (g.key r r) q) (g.coded r) (g.closed r) f s hp
    (fun _ _ _ h => decide_one hr h.1 _ _) (fun _ _ _ _ u a => settled_down u.2.2 a)
  obtain ⟨q,v,b⟩ := decide_all hr l.1 s
  refine ⟨q,v.trans l,?_⟩
  rintro i y hi (hy|rfl)
  · exact b _ _ hi hy
  have a := settled_down v.2.2 (m _ hi)
  exact ⟨a,a⟩

def near (V : ZFCModel.{0}) (p M r i x : V.obj) :=
  V.atPair (ink V p) i x ∨ x = r ∧ V.mem i M

def suggest (g : System V) (p M r x y : V.obj) :=
  ∃ i, V.mem i M ∧ near V p M r i x ∧ near V p M r i y ∧ g.hit i (g.key x y) p

def tint (g : System V) (p M r F H x y : V.obj) :=
  (V.atPair F x y ∧ V.atPair H x y) ∨ (¬V.atPair F x y ∧ g.suggest p M r x y)

def Boundary (V : ZFCModel.{0}) (p r x y : V.obj) :=
  (V.mem x (vertices V p) ∨ x = r) ∧ (V.mem y (vertices V p) ∨ y = r) ∧ (x = r ∨ y = r)

def Calls (V : ZFCModel.{0}) (p M r i x y : V.obj) :=
  V.mem i M ∧ near V p M r i x ∧ near V p M r i y

def Good (g : System V) (p M r F H : V.obj) :=
  ∀ x y, Boundary V p r x y → ∀ i, Calls V p M r i x y →
    (V.atPair F x y → (g.hit i (g.key x y) p ↔ V.atPair H x y)) ∧
    (¬V.atPair F x y → ∀ j, Calls V p M r j x y → j = i)

theorem tint_iff {M : V.obj} (a : g.Good p M r F H) (h : Boundary V p r x y)
    (s : Calls V p M r i x y) : g.tint p M r F H x y ↔ g.hit i (g.key x y) p := by
  obtain ⟨d,u⟩ := a _ _ h i s
  by_cases b : V.atPair F x y
  · simp only [tint,b,true_and,not_true_eq_false,false_and,or_false]
    exact (d b).symm
  simp only [tint,b,false_and,not_false_eq_true,true_and,false_or]
  constructor
  · rintro ⟨j,e,l,t,m⟩
    rwa [u b j ⟨e,l,t⟩] at m
  exact fun v => ⟨i,s.1,s.2.1,s.2.2,v⟩
end System
end Canvas
end
end IU1634.Native
