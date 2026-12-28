import GlassOrder1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Glass
open Tail (Book)
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w u' i' j' : V.obj}
open IU16410 (FiniteSet)
namespace System
variable {s : System V}

theorem merge (a : s.order.valid p) (b : s.order.valid q) (t : opens V p = opens V q)
    (h : Compatible (add V s.X V.omega) (grid V p) (grid V q)) :
    Compatible s.order p q := by
  obtain ⟨C,c,d⟩ := h
  let R := join V (bans V p) (bans V q)
  let r := record V C (opens V p) R
  have l : V.sub (bans V p) R := fun _ h => (join_iff _ _ _ _).mpr (.inl h)
  have v : V.sub (bans V q) R := fun _ h => (join_iff _ _ _ _).mpr (.inr h)
  have u : Ext V r q := by
    simp only [Ext,r,grid,opens,bans,record,π₀_pair,π₁_pair]
    exact ⟨d.2.2,by unfold opens at t; rw [t]; exact fun _ h => h,v⟩
  have g : ListOf V V.omegaTwo R :=
    ⟨finite_union a.1.2.2.2.1 b.1.2.2.2.1,fun _ h =>
      ((join_iff _ _ _ _).mp h).elim (a.1.2.2.2.2 _) (b.1.2.2.2.2 _)⟩
  have m : Refines s.order r p := by
    apply extend a c.1 c.2.2 a.1.2.2.1 (fun _ h => h) g l
    · intro n m x y h ne
      obtain ⟨p',j,e⟩ := b.2.1 _ _ _ _ (((join_iff _ _ _ _).mp h).resolve_left ne)
      exact ⟨_,j,u.trans e⟩
    intro n m x y k i f h ne
    have e := ((join_iff _ _ _ _).mp f).resolve_left (fun f => ne ⟨f,h⟩)
    rw [t] at h
    exact (b.2.2 _ _ _ _ _ _ e h).imp (d.2.2 _) (d.2.2 _)
  exact ⟨_,m,m.1,b,u⟩

theorem chain (s : System V) : Chain s.order V.omega := by
  intro A a
  obtain ⟨L,j,t⟩ := lists (omegaInf V)
  obtain ⟨R,e⟩ := V.defineRel L A (fun i p => i = opens V p) (by cells1634)
  apply cover_bound (r:=R) (omegaInf V) j
  · intro p hp
    have w := (t _).mpr (a.1 _ hp).1.2.2.1
    exact ⟨_,w,(e.2 _ _ w hp).mpr rfl⟩
  intro i hi S m
  have f (p) (hp : V.mem p S) : V.mem p A ∧ i = opens V p := by
    obtain ⟨u,v⟩ := (m _).mp hp
    exact ⟨u,(e.2 _ _ hi u).mp v⟩
  have agree {p q} (hp : V.mem p S) (hq : V.mem q S)
      (u : Compatible (add V s.X V.omega) (grid V p) (grid V q)) : p = q :=
    a.2 _ _ (f _ hp).1 (f _ hq).1 (merge (a.1 _ (f _ hp).1) (a.1 _ (f _ hq).1)
      ((f _ hp).2.symm.trans (f _ hq).2) u)
  have sub : V.sub V.omegaTwo V.K := V.laws.K_spec.1.1.1.1 _ (IU16410.two_lt_K V)
  obtain ⟨X,_,d,_⟩ := id (add_coded V s.X V.omega)
  obtain ⟨U,v,_⟩ := image_sub (fieldDF V false) S X
    (fun _ hp => (d _).mpr (a.1 _ (f _ hp).1).1.2.1)
  have anti : Anti (add V s.X V.omega) U := by
    constructor
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := (v _).mp hx
      exact (a.1 _ (f _ hp).1).1.2.1
    intro x y hx hy b
    obtain ⟨p,hp,rfl⟩ := (v _).mp hx
    obtain ⟨q,hq,rfl⟩ := (v _).mp hy
    exact congrArg (π₀ V) (agree hp hq b)
  apply IU16410.ZFCModel.trans _ (grid_ccc s.coords sub _ anti)
  obtain ⟨F,b⟩ := V.defineRel S U (fun p x => grid V p = x) (by cells1634)
  apply disjoint_codes b (fun _ hp => ⟨_,(v _).mpr ⟨_,hp,rfl⟩,rfl⟩)
  intro p q x hp hq hx w z
  apply agree hp hq
  rw [w,z]
  exact ⟨_,self (anti.1 _ hx),self (anti.1 _ hx)⟩
end System
end Glass
end
end IU1634.Native
