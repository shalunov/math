import CanvasPaint1634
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
variable {M : V.obj}

def Decisive (g : System V) (p M r : V.obj) :=
  ∀ i y, V.mem i M → (V.mem y (vertices V p) ∨ y = r) → g.answered r i y p

theorem Added.current (w : g.Added p M r F H q) (hr : V.mem r V.omegaTwo)
    (hp : (g.cut r).valid p) (a : g.Good p M r F H)
    (h : Boundary V p r x y) (s : Calls V p M r i x y)
    (t : g.settled r i (g.key x y) p) : g.law g.H r i x y q := by
  refine ⟨_,(g.earlier_iff hr).mpr hp,w.down,?_⟩
  rw [w.edge _ _ h,tint_iff a h s]
  rcases t with m|b
  · exact .inl ⟨m,m⟩
  exact .inr ⟨b _ ((g.earlier_iff hr).mpr hp) (Canvas.refl V p),b⟩

theorem Added.legal (w : g.Added p M r F H q) (hr : V.mem r V.omegaTwo)
    (hp : (g.cut r).valid p) (u : g.Decisive p M r) (a : g.Good p M r F H) :
    (g.cut (V.succ r)).valid q := by
  refine ⟨w.valid,?_,?_⟩
  · intro y h
    exact (V.mem_succ _ _).mpr (((w.dom _).mp h).imp_left (hp.2.1 _))
  intro z hz i y hy l k
  have iz := (w.ink_eq _ _).mp l
  have iy := (w.ink_eq _ _).mp k
  rcases (V.mem_succ _ _).mp hz with j|rfl
  · have t := Face.within_sub (ord_mem (inf_two V).1.1 hr) j _ hy
    have ip := iz.resolve_right (fun v => never (v.1 ▸ j))
    have iq := iy.resolve_right (fun v => never (v.1 ▸ t))
    obtain ⟨f,g⟩ := hp.2.2 _ j _ _ hy ip iq
    exact ⟨persist f w.down (hp.1.pt ip).2 (hp.1.pt iq).2,
      persist g w.down (hp.1.pt iq).2 (hp.1.pt ip).2⟩
  have mi := (iz.resolve_left fun j => never (hp.2.1 _ (hp.1.pt j).2)).2
  have yv := (w.dom _).mp (w.valid.pt k).2
  obtain ⟨f,g⟩ := u i y mi yv
  exact ⟨w.current hr hp a ⟨.inr rfl,yv,.inl rfl⟩ ⟨mi,iz,iy⟩ f,
    w.current hr hp a ⟨yv,.inr rfl,.inr rfl⟩ ⟨mi,iy,iz⟩ g⟩

theorem install (hr : V.mem r V.omegaTwo) (hp : (g.cut r).valid p)
    (s : V.sub M (stages V p)) (e : ∀ i, V.mem i M → V.atPair g.R i r)
    (a : ∀ q, Refines (g.cut r) q p → g.Good q M r F H) :
    ∃ t q, Refines (g.cut r) t p ∧ g.Added t M r F H q ∧ (g.cut (V.succ r)).valid q := by
  have b := IU16410.ZFCModel.trans (sub_bound s) hp.1.2.1.2
  obtain ⟨t,l,u⟩ := decided hr hp b
  obtain ⟨q,w⟩ := paint hr l.1 (fun _ h => l.2.2.1 _ (s _ h)) e F H
  exact ⟨t,q,l,w,w.legal hr l.1 u (a _ l)⟩

end System
end Canvas
end
end IU1634.Native
