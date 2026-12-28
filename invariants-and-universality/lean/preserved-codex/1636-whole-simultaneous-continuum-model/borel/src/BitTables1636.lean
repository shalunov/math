import InternalClosed1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace BorelHosts
open IU1634.Native.Palette (pair_of)
open Syntax.LMSW (Square Algebra ClosedSet agrees)
variable {U W F L M H : V.obj}

abbrev Cantor (V : ZFCModel.{0}) := V.power V.omega

def Factors (V : ZFCModel.{0}) (D i : V.obj) :=
  ∀ K, V.AtMost K (Cantor V) → ∀ R, ∃ L M, V.Map L K (Cantor V) ∧ V.Map M K (Cantor V) ∧
    ∀ x y, V.mem x K → V.mem y K → (V.atPair R x y ↔
      V.mem i (V.app D (V.ordered (V.app L x) (V.app M y))))

theorem factors (b : V.Product (Cantor V) (Cantor V) Z) (u : Square V.toSets (Cantor V) Z D)
    (hi : V.mem i V.omega) : Factors V D i := by
  intro K a R
  obtain ⟨I,J,m,w⟩ := Palette.inverse a
  obtain ⟨H,h,t⟩ := Glass.System.assemble V Z
    (R:=fun z _ => V.atPair R (V.ev J (π₀ V z)) (V.ev J (π₁ V z))) (by cells1634)
  obtain ⟨r,s,j,k,e⟩ := u.2 H h
  have l (F) (q : V.Map F (Cantor V) (Cantor V)) :
      ∃ f, V.Map f K (Cantor V) ∧ ∀ x, V.mem x K → V.app f x = V.app F (V.ev I x) := by
    obtain ⟨f,p,v⟩ := V.func K (Cantor V) (fun y => V.ev F (V.ev I y))
      (by cells1634) (fun _ y => ev_mem q (ev_mem m y))
    exact ⟨f,p,fun _ y => (ev_map p y).symm.trans ((v _ y).trans (ev_map q (ev_mem m y)))⟩
  obtain ⟨L,p,f⟩ := l r j
  obtain ⟨M,q,g⟩ := l s k
  refine ⟨L,M,p,q,fun x y hx hy => ?_⟩
  have a := ev_mem m hx
  have c := ev_mem m hy
  have z := t _ (pair_of b a c) i hi
  rw [ev_map h (pair_of b a c),π₀_pair,π₁_pair,w _ hx,w _ hy] at z
  rw [f _ hx,g _ hy,←e _ _ a c]
  exact z.symm

theorem bits_borel (b : V.Product (Cantor V) (Cantor V) Z)
    (h : Syntax.LMSW.Sigma V.toSets (Cantor V) Z D) :
    Syntax.LMSW.Borel V.toSets (Cantor V) Z D := by
  intro i hi C c
  have r := V.laws.infinity.1.1
  obtain ⟨A,a,_⟩ := (c.2.1 _ r).1
  have w : Family V Z C := ⟨c.1,⟨A,a⟩,c.2.2.1,c.2.2.2⟩
  have f : Reads V Z C (π₀ V) := by
    intro n hn
    obtain ⟨Y,m,t⟩ := (c.2.1 _ hn).1
    refine ⟨Y,m,?_⟩
    intro p hp
    obtain ⟨x,y,hx,hy,rfl⟩ := (b _).mp hp
    simp only [π₀_pair]
    exact t _ _ hx hy
  have g : Reads V Z C (π₁ V) := by
    intro n hn
    obtain ⟨Y,m,t⟩ := (c.2.1 _ hn).2
    refine ⟨Y,m,?_⟩
    intro p hp
    obtain ⟨x,y,hx,hy,rfl⟩ := (b _).mp hp
    simp only [π₁_pair]
    exact t _ _ hx hy
  obtain ⟨B,u,v⟩ := w.bit (g₀:=π₀ V) (g₁:=π₁ V) (fieldDF V false) (fieldDF V true) f g
    (by intro t ht;obtain ⟨x,y,hx,_,rfl⟩ := (b _).mp ht;rw [π₀_pair];exact hx)
    (by intro t ht;obtain ⟨x,y,_,hy,rfl⟩ := (b _).mp ht;rw [π₁_pair];exact hy) h hi
  refine ⟨B,u,fun x y hx hy => ?_⟩
  have k := v _ (pair_of b hx hy)
  simp only [π₀_pair,π₁_pair] at k
  exact k

end BorelHosts
end IU1636.Relative
