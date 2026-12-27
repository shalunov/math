import IU11121IndexedStep
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

open IU11121.Forcing (Intersection intersection cap_event)
variable (P : Data V j x b c f g)

def Totals (V : ZFCModel.{0}) (g p s : V.obj) :=
  (∃ d, V.Map s V.omega d) ∧ V.app s V.empty = V.empty ∧
    ∀ n, V.mem n V.omega → Cut V.toSets (V.app s n) ∧
      Add V.toSets (V.app s n) (V.app g (V.app p n)) (V.app s (V.succ n))

def Accumulate (V : ZFCModel.{0}) (g p r t : V.obj) :=
  ∃ n x a y, r = V.ordered n x ∧ V.atPair p n a ∧ V.atPair g a y ∧ Add V.toSets x y t

theorem dAcc (V : ZFCModel.{0}) (g p r t : Nat) :
    V.D (fun z => Accumulate V (z g) (z p) (z r) (z t)) := by
  unfold Accumulate
  repeat' first | apply dAdd | apply D.atPair | apply D.orderedEq | apply D.both | apply D.some

theorem all_cuts (V : ZFCModel.{0}) : ∃ d, ∀ t, V.mem t d ↔ Cut V.toSets t := by
  obtain ⟨q,pr⟩ := V.cartesian V.omega V.omega
  obtain ⟨d,h⟩ := V.cut (V.power q) (V.env q) (fun z => Cut V.toSets (z 0)) (dCut V 0)
  exact ⟨d,fun t => (h _).trans (and_iff_right_of_imp (cut_bound (V := V) pr))⟩

def Prefixes (V : ZFCModel.{0}) (b p q : V.obj) :=
  V.Map q V.omega b ∧ V.app q V.empty = V.empty ∧
    ∀ n, V.mem n V.omega → UnionOf V.toSets (V.app q n) (V.app p n) (V.app q (V.succ n))

include P

theorem Data.totals (mp : V.Map p V.omega b) : ∃ s, Totals V g p s := by
  obtain ⟨d,cuts⟩ := all_cuts V
  obtain ⟨u,pr⟩ := V.cartesian V.omega d
  obtain ⟨_,mg⟩ := P.ext.1
  obtain ⟨r,h⟩ := V.relate u d (push g (V.env p))
    (fun z => Accumulate V (z 2) (z 3) (z 0) (z 1)) (dAcc V 5 6 0 1)
  obtain ⟨l,m,sel⟩ := select h (by
    intro i hi
    obtain ⟨n,x,hn,hx,e⟩ := (pr _).mp hi
    have a := mp.2 _ hn
    obtain ⟨t,ct,s⟩ := add_exists ((cuts _).mp hx) (P.cut a.1)
    exact ⟨t,(cuts _).mpr ct,n,x,_,_,e,a.2,(mg.2 _ a.1).2,s⟩)
  obtain ⟨s,ms,init,rule⟩ := indexed_step (V := V) pr m ((cuts _).mpr (zero_cut V))
  refine ⟨s,⟨_,ms⟩,init,?_⟩
  intro n hn
  have sn := (ms.2 _ hn).1
  refine ⟨(cuts _).mp sn,?_⟩
  have req : Accumulate V g p (V.ordered n (V.app s n)) (V.app l (V.ordered n (V.app s n))) :=
    sel _ ((pr _).mpr ⟨n,_,hn,sn,rfl⟩)
  obtain ⟨i,v,a,y,e,pa,gy,ad⟩ := req
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  rw [rule _ hn,map_at mp pa,map_at mg gy]
  exact ad

theorem Data.prefixes (mp : V.Map p V.omega b) : ∃ q, Prefixes V b p q := by
  obtain ⟨u,pr⟩ := V.cartesian V.omega b
  obtain ⟨r,h⟩ := V.relate u b (V.env p)
    (fun z => ∃ n x a, z 0 = V.ordered n x ∧ V.atPair (z 2) n a ∧ UnionOf V.toSets x a (z 1))
    (by unfold UnionOf; int16410)
  obtain ⟨l,m,sel⟩ := select h (by
    intro i hi
    obtain ⟨n,x,hn,hx,e⟩ := (pr _).mp hi
    have a := mp.2 _ hn
    obtain ⟨t,ct,s⟩ := event_cup P.alg hx a.1
    exact ⟨t,ct,n,x,_,e,a.2,s⟩)
  obtain ⟨q,mq,init,rule⟩ := indexed_step (V := V) pr m (event_empty P.alg)
  refine ⟨q,mq,init,?_⟩
  intro n hn
  obtain ⟨i,v,a,e,pa,un⟩ := sel _ ((pr _).mpr ⟨n,_,hn,(mq.2 _ hn).1,rfl⟩)
  change V.ordered n (V.app q n) = V.ordered i v at e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  change V.atPair p n a at pa
  rw [rule _ hn,map_at mp pa]
  exact un

end
end IU11121.ProductSpace

