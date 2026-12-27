import Model874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

open scoped IU.SmallTests
variable (z : ZF B.toSets)
variable {f R T x y i : B.obj}

theorem sm_order (x y : B.obj) : IU.SmallTests.OP (B.ordered x y) x y :=
  ⟨_,_,fun a => (B.pair_spec x x a).trans (iff_of_eq (or_self _)),B.pair_spec x y,B.pair_spec _ _⟩
theorem sm_eq {p : B.obj} (h : IU.SmallTests.OP p x y) : p = B.ordered x y := by
  obtain ⟨s,t,a,b,c⟩ := h
  have e := B.ext s (B.singleton x) (fun i => (a i).trans
    ((B.pair_spec x x i).trans (iff_of_eq (or_self _))).symm)
  have g := B.ext t (B.pair x y) (fun i => (b i).trans (B.pair_spec x y i).symm)
  subst s; subst t
  exact B.ext _ _ (fun i => (c i).trans (B.pair_spec _ _ i).symm)

theorem sm_get : IU.SmallTests.Get f x y ↔ B.atPair f x y := by
  constructor
  · rintro ⟨p,h,e⟩
    obtain rfl := sm_eq h
    exact e
  · exact fun e => ⟨_,sm_order _ _,e⟩

include z
theorem sm_map : IU.SmallTests.MapTo f R T ↔ B.Map f R T := by
  constructor
  · rintro ⟨⟨k,g,s⟩,t⟩
    have r {i y : B.obj} (e : IU.SmallTests.Get f i y) : B.app f i = y :=
      z.application _ _ _ (sm_get.mp e) (fun _ u => s _ _ _ (sm_get.mpr u) e)
    constructor
    · intro p hp
      obtain ⟨a,b,m,h⟩ := k _ hp
      exact ⟨a,m,by rw [r (show IU.SmallTests.Get f a b from ⟨_,h,hp⟩),sm_eq h]⟩
    · intro a m
      obtain ⟨y,e⟩ := g _ m
      rw [r e]
      exact ⟨t _ _ e,sm_get.mp e⟩
  · intro h
    refine ⟨⟨?_,fun i m => ⟨_,sm_get.mpr (h.2 i m).2⟩,?_⟩,?_⟩
    · intro p hp
      obtain ⟨a,m,rfl⟩ := h.1 _ hp
      exact ⟨_,_,m,sm_order _ _⟩
    · exact fun _ _ _ a b => (z.app_eq h (sm_get.mp a)).symm.trans (z.app_eq h (sm_get.mp b))
    · intro i y e
      rw [← z.app_eq h (sm_get.mp e)]
      obtain ⟨a,u,t⟩ := h.1 _ (sm_get.mp e)
      obtain ⟨rfl,_⟩ := op_inj (M:=B) t
      exact (h.2 _ u).1

theorem sm_cantor (hc : maps B.toSets B.omega B.two R) : IU.SmallTests.CantorSpace R B.omega :=
  ⟨B.two,⟨B.empty,B.one,B.empty_spec,(z.succ_mem · _),(z.succ_mem · _)⟩,
    fun x => (hc x).trans (sm_map z).symm⟩

theorem maps_val (h : B.Map f B.omega B.omega) : Graph (val B f) f := by
  have e (i : N B) : (val B f i).v = B.app f i.v := by
    rw [val,on_map z h i.ok,asN_v (M:=B) ⟨_,(h.2 _ i.ok).1⟩]
  intro t
  constructor
  · intro m
    obtain ⟨v,g,rfl⟩ := h.1 _ m
    exact ⟨⟨v,g⟩,by rw [e]⟩
  · rintro ⟨i,rfl⟩
    rw [e]
    exact (h.2 _ i.ok).2

#print axioms sm_map
#print axioms sm_cantor
#print axioms maps_val
end IU874.Link
