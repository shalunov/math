import IU892Timed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 220000
noncomputable section
namespace IU892Transfer
open IU.SmallTests
open IU823FO (N Fn Inside graphOf val read pairPlay S)
universe u
variable {X : Type u} [L.Structure X] {w r s W : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

theorem pad_at {a : Fn B} (ha : Inside a) (n i : N B) (hi : i < n) :
    SameAt (graphOf (pad a n)) (graphOf a) i.v := by
  intro u v hu hv
  have g := (pad_inside ha n).graph
  have e := (graph_map Z hw g).single hu (graph_at Z hw g i)
  rw [pad,ite_eq_left hi] at e
  exact e.trans ((graph_map Z hw ha.graph).single (graph_at Z hw ha.graph i) hv)

theorem pad_before {a : Fn B} (ha : Inside a) (n k : N B) (hk : n ≤ k) :
    AgreeBefore (graphOf (pad a k)) (graphOf a) n.v := by
  intro j hj
  let i : N B := ⟨j,Omega.closed Z hw n.ok j hj⟩
  have h : i < n := hj
  exact pad_at Z hw ha k i (by rcases hk with rfl|h' ; exact h; exact IU823FO.trans h h')

theorem response_at (hr : PowerOf r w w) (hs : MapTo s r r)
    {a : Fn B} (ha : Inside a) (n : N B) :
    Get s (graphOf a) (read B s (graphOf a)) ∧
    Get (read B s (graphOf a)) n.v (val B (read B s (graphOf a)) n).v := by
  obtain ⟨t,ht⟩ := hs.total ((hr _).mpr (graph_map Z hw ha.graph))
  rw [read_get Z hw hs ht]
  exact ⟨ht,graph_at Z hw (map_graph Z hw ((hr t).mp (hs.range ht))) n⟩

theorem played {p q : Fn B} (hp : Inside p) (hq : Inside q) :
    (∃ z, pairPlay p q z ∧ z ∈ₘ W) ↔ Get W (graphOf p) (graphOf q) := by
  constructor
  · rintro ⟨z,⟨a,b,g,h,rfl⟩,hz⟩
    rw [g.eq hp.graph,h.eq hq.graph] at hz
    exact (atPair Z hw _ _ _).mp hz
  · exact fun h => ⟨_,⟨_,_,hp.graph,hq.graph,rfl⟩,(atPair Z hw _ _ _).mpr h⟩

theorem native_AD (ad : AD w) : IU823FO.AD B := by
  intro W hW
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨u,hu⟩ := Z.product r r
  have sub : Sub W u := by
    intro z hz
    obtain ⟨p,q,f,g,hp,hq,rfl⟩ := hW z hz
    exact hu.get ((hr f).mpr (graph_map Z hw hp)) ((hr g).mpr (graph_map Z hw hq))
      (ordered Z hw f g)
  have atGraph {a : Fn B} (ha : Inside a) (s : X) (hs : MapTo s r r) :
      Get s (graphOf a) (read B s (graphOf a)) :=
    (response_at Z hw hr hs ha 0).1
  rcases ad r u W hr hu sub with ⟨s,hs,hwin⟩|⟨s,hs,hwin⟩
  · left
    refine ⟨timed (M:=B) true s,timed_inside (M:=B) true s,fun p q hp hq h => iff_true_intro ?_⟩
    apply (played Z hw hp hq).mpr
    have g := atGraph hq s hs.1
    have eq : p = val B (read B s (graphOf q)) := by
      funext i
      have e : p i = timed (M:=B) true s (key true p q i) := by
        simpa only [key,ite_true] using h i
      rw [e,timed_read true s hp hq]
      obtain ⟨gd,hd⟩ := response_at Z hw hr hs.1 (pad_inside hq i) i
      have t := hs.2 _ _ _ _ i.v gd g i.ok
        (pad_before Z hw hq i i (IU823FO.refl i))
      exact  IU823FO.N.ext (t _ _ hd (response_at Z hw hr hs.1 hq i).2)
    have m := map_graph Z hw ((hr _).mp (hs.1.range g))
    rw [← eq] at m
    rw [hp.graph.eq m]
    exact hwin _ _ g
  · right
    refine ⟨timed (M:=B) false s,timed_inside (M:=B) false s,fun p q hp hq h => iff_false_intro ?_⟩
    rw [played Z hw hp hq]
    have g := atGraph hp s hs.1
    have eq : q = val B (read B s (graphOf p)) := by
      funext i
      have e : q i = timed (M:=B) false s (key false p q i) := by
        simpa only [key,Bool.false_eq_true,ite_false] using h i
      rw [e,timed_read false s hp hq]
      obtain ⟨gd,hd⟩ := response_at Z hw hr hs.1 (pad_inside hp (S i)) i
      have t := hs.2 _ _ _ _ i.v gd g i.ok
        (pad_before Z hw hp i (S i) (.inr (IU823FO.next i)))
        (pad_at Z hw hp (S i) i (IU823FO.next i))
      exact  IU823FO.N.ext (t _ _ hd (response_at Z hw hr hs.1 hp i).2)
    have m := map_graph Z hw ((hr _).mp (hs.1.range g))
    rw [← eq] at m
    rw [hq.graph.eq m]
    exact hwin _ _ g

#check native_AD
#print axioms native_AD
end IU892Transfer
