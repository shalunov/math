import NativeCardinals1634
import DefRecursion16410

/-! Maximal pairwise compatible subfamilies in the ground. The recursion
uses only internal separation and foundation, so external well-foundedness
of the enumeration is unnecessary. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

variable {V : ZFCModel.{0}} {A r s t a b i j : V.obj}

private def step (V : ZFCModel.{0}) (r s i : V.obj) :=
  ∀ j, V.mem j i → V.mem j s → V.atPair r i j

private def prefixOK (V : ZFCModel.{0}) (r s a : V.obj) :=
  ∀ i, V.mem i a → (V.mem i s ↔ step V r s i)

private theorem agree (o : V.Ordinal a) (x : prefixOK V r s a) (y : prefixOK V r t a) :
    ∀ i, V.mem i a → (V.mem i s ↔ V.mem i t) := by
  refine IU16410.Construct.induct (fun i => V.mem i s ↔ V.mem i t) (by slots1634) o.1 ?_
  intro i m h
  rw [x _ m,y _ m]
  exact ⟨fun u j l v => u j l ((h _ l).mpr v),fun u j l v => u j l ((h _ l).mp v)⟩

private theorem greedy (o : V.Ordinal a) (r : V.obj) :
    ∃ t, V.sub t a ∧ prefixOK V r t a := by
  obtain ⟨t,k⟩ := V.defineSet a (fun i => ∃ s, prefixOK V r s i ∧ step V r s i)
    (by unfold prefixOK step; slots1634)
  refine ⟨t, fun i m => ((k _).mp m).1,?_⟩
  unfold prefixOK
  refine IU16410.Construct.induct (fun i => V.mem i t ↔ step V r t i) (by unfold step; slots1634) o.1 ?_
  intro i m hyp
  refine ⟨fun h => ?_, fun h => (k i).mpr ⟨m,t,hyp,h⟩⟩
  obtain ⟨_,s,l,y⟩ := (k i).mp h
  exact fun j n z => y j n ((agree (ord_mem o m) hyp l _ n).mp z)

def Maximal (V : ZFCModel.{0}) (A S : V.obj) (R : V.obj → V.obj → Prop) :=
  V.sub S A ∧
  (∀ x y, V.mem x S → V.mem y S → x ≠ y → R x y) ∧
  ∀ x, V.mem x A → (∀ y, V.mem y S → R x y) → V.mem x S

theorem maximal {R : V.obj → V.obj → Prop} (A : V.obj)
    (d : Bin V R) (sym : ∀ x y, V.mem x A → V.mem y A → R x y → R y x) :
    ∃ S, Maximal V A S R := by
  obtain ⟨a,o,e⟩ := V.laws.choice A
  obtain ⟨f,m,_,onto⟩ := antisymm (sym_bound e) (IU16410.small_of_equinum e)
  obtain ⟨w,wk⟩ := V.defineRel A A R d
  obtain ⟨r,k⟩ := V.defineRel a a
    (fun i j => ∃ x y, V.atPair f i x ∧ V.atPair f j y ∧ V.atPair w x y) (by slots1634)
  have atR (i j) (hi : V.mem i a) (hj : V.mem j a) :
      V.atPair r i j ↔ R (V.app f i) (V.app f j) := by
    rw [k.2 _ _ hi hj,← wk.2 _ _ (m.2 _ hi).1 (m.2 _ hj).1]
    constructor
    · rintro ⟨x,y,u,v,g⟩
      rwa [map_at m u,map_at m v]
    · exact fun h => ⟨_,_,(m.2 _ hi).2,(m.2 _ hj).2,h⟩
  obtain ⟨t,u,l⟩ := greedy o r
  obtain ⟨S,q⟩ := V.defineSet A (fun x => ∃ i, V.mem i t ∧ V.atPair f i x) (by slots1634)
  have get (i) (hi : V.mem i t) : V.mem (V.app f i) S :=
    (q _).mpr ⟨(m.2 _ (u _ hi)).1,i,hi,(m.2 _ (u _ hi)).2⟩
  refine ⟨S,fun x h => ((q _).mp h).1,?_,?_⟩
  · intro x y hx hy ne
    obtain ⟨ax,i,hi,xi⟩ := (q _).mp hx
    obtain ⟨ay,j,hj,yj⟩ := (q _).mp hy
    have he := map_at m xi
    have fe := map_at m yj
    subst x y
    have ai := u _ hi
    have aj := u _ hj
    rcases o.2.2 _ _ ai aj with eq|lt|lt
    · exact (ne (congrArg _ eq)).elim
    · exact sym _ _ ay ax ((atR j i aj ai).mp ((l _ aj).mp hj _ lt hi))
    · exact (atR i j ai aj).mp ((l _ ai).mp hi _ lt hj)
  · intro x hx ok
    obtain ⟨i,hi,rfl⟩ := onto _ hx
    exact get i ((l _ hi).mpr fun j _ hj => (atR i j hi (u _ hj)).mpr (ok _ (get j hj)))

end IU1634.Native
