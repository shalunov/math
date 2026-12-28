import StripAbstract1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Strip
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w i' j' : V.obj}
open Glass.System (assemble)
namespace Grid
variable {s : Grid V}

def Uses (V : ZFCModel.{0}) (p x : V.obj) := ∃ v, V.atPair p x v

theorem restrict (a : s.order.valid p) (h : V.sub q p) : s.order.valid q := by
  obtain ⟨D,u,⟨n,hn,b⟩,m⟩ := a
  obtain ⟨B,f⟩ := V.defineSet D (Uses V q) (by unfold Uses; cells1634)
  have l : V.sub B D := fun _ t => ((f _).mp t).1
  have k (x v) (e : V.atPair q x v) : V.app q x = v :=
    V.laws.application _ _ _ e fun _ t => (map_at m (h _ t)).symm.trans (map_at m (h _ e))
  refine ⟨B,fun _ t => u _ (l _ t),⟨_,hn,IU16410.ZFCModel.trans (sub_bound l) b⟩,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := m.1 _ (h _ ht)
    exact ⟨_,(f _).mpr ⟨hx,_,ht⟩,congrArg _ (k _ _ ht).symm⟩
  intro x hx
  obtain ⟨v,t⟩ := ((f _).mp hx).2
  rw [k _ _ t]
  exact ⟨(pair_domain m (h _ t)).2,t⟩

theorem together (g : Generic s.order G) (hp : p ∈ G) (hq : q ∈ G) :
    join V p q ∈ G := by
  obtain ⟨r,hr,l,k⟩ := g.directed _ hp _ hq
  have sub : V.sub (join V p q) r := fun _ h => ((join_iff _ _ _ _).mp h).elim (l.2.2 _) (k.2.2 _)
  exact g.weaker _ hr _ ⟨l.1,restrict l.1 sub,sub⟩

theorem setbit (a : s.order.valid p) (hx : V.mem x s.X) (h : ¬ Uses V p x)
    (v : V.mem u V.two) :
    ∃ q, Refines s.order q p ∧ V.atPair q x u := by
  obtain ⟨f,m,t⟩ := V.func (V.singleton x) V.two (fun _ => u) (DF.const _ u) (fun _ _ => v)
  obtain ⟨n,hn,y⟩ := V.finite_single x
  have e (i) (k : V.mem i (V.singleton x)) : i = x := (V.singleton_iff_mem _ _).mp k
  have k : s.order.valid f := ⟨_,fun _ w => (e _ w).symm ▸ hx,⟨_,hn,IU16410.small_of_equinum y⟩,m⟩
  obtain ⟨q,l,r⟩ := partial_union (finite_join V) a k (by
    intro i z w b c
    rw [e _ (pair_domain m c).1] at b
    exact (h ⟨_,b⟩).elim)
  have j := (V.singleton_iff_mem x x).mpr rfl
  have d : V.atPair f x u := by rw [←t _ j,ev_map m j];exact (m.2 _ j).2
  exact ⟨_,l,r.2.2 _ d⟩

theorem erase (a : s.order.valid p) (x : V.obj) :
    ∃ q, Refines s.order p q ∧ ¬Uses V q x ∧
      ∀ r, ¬Uses V r x → Compatible s.order q r → Compatible s.order p r := by
  obtain ⟨q,b⟩ := V.defineSet p (fun t => ¬π₀ V t = x) (by cells1634)
  have w : V.sub q p := fun _ t => ((b _).mp t).1
  refine ⟨_,⟨a,restrict a w,w⟩,?_,?_⟩
  · rintro ⟨_,h⟩
    exact ((b _).mp h).2 (π₀_pair _ _ _)
  rintro r u ⟨_,e,l⟩
  apply partial_union (finite_join V) a l.2.1
  intro i y z h k
  have v : V.atPair q i y := (b _).mpr ⟨h,by rw [π₀_pair]; exact fun f => u ⟨z,f ▸ k⟩⟩
  obtain ⟨_,_,_,m⟩ := e.1
  exact (map_at m (e.2.2 _ v)).symm.trans (map_at m (l.2.2 _ k))

theorem support (a : s.order.valid p) : V.AtMost p V.omega := by
  obtain ⟨D,_,⟨_,hn,w⟩,m⟩ := a
  exact IU16410.ZFCModel.trans (graph_size m)
    (IU16410.ZFCModel.trans w (sub_bound (V.omega_ord.1 _ hn)))

end Grid
end Strip
end
end IU1634.Native
