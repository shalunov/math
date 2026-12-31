import MartinLR.Grid.Persists
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

namespace Engine
variable {P : Engine M} {p' : N M} {f' g' : Fn M}

theorem Times.up (h : P.Times f g p k j n) (u : n ≤ s) : P.Times f g p k j s :=
  ⟨⟨h.1.1,ll h.1.2 u⟩,fun i t =>
    let a := h.2 i t
    ⟨⟨a.1.1,ll a.1.2 u⟩,a.2.1,ll a.2.2 u⟩⟩

theorem Within.up (h : P.Within f g p k j n) (u : n ≤ s) : P.Within f g p k j s :=
  ⟨fun i t => (h.1 i t).up u,h.2.up u⟩

def Stamp (P : Engine M) (X : Real M) (s p k j : N M) :=
  P.Within (P.answers X s) (P.supports X s) p k j s ∧
  P.Ordered (P.answers X s) (P.supports X s) p k j

def event (P : Engine M) (X : Real M) (s p k j : N M) := P.wordPoint (Cyl X s) p k j

def Occurs (P : Engine M) (X : Real M) (k p j d a : N M) :=
  ∃ s q, Reader.previous k q = p ∧ P.Stamp X s q k j ∧
    dAt (P.event X s q k j) = d ∧ aAt (P.event X s q k j) = a

theorem checkD {Q : N M → Prop} {I : Γ → N M} (h : Check o Q) (i : Num A I) :
    D A (fun z => Q (I z)) := by
  have a := h.choose (kon 1) (kon 0)
  apply (((FnV.fixed a.1).call i).eq (Num.const 1)).congr
  intro z
  split
  next d => exact iff_of_true rfl d
  next d => exact iff_of_false (Ne.symm nz) d

namespace Effective
variable (cfg : Effective P w e)
include cfg

theorem stampD {L B H J : Γ → N M} (X : Real M)
    (s : Num A L) (p : Num A B) (k : Num A H) (j : Num A J) :
    D A (fun z => P.Stamp X (L z) (B z) (H z) (J z)) := by
  have b := ident (o:=IU823FO.bit w) |>.left
  have y := (cfg.withinPC b ident.right.left ident.right.right.left ident.right.right.right b.left).both
    (cfg.orderPC b ident.right.left ident.right.right.left ident.right.right.right)
  have v := checkD y ((cylD (RV.const X) s).cp (p.cp (k.cp j)))
  simp only [lo_cp,hi_cp,Cyl,lo_tab] at v
  exact v

theorem eventD {L B H J : Γ → N M} (X : Real M)
    (s : Num A L) (p : Num A B) (k : Num A H) (j : Num A J) :
    Num A (fun z => P.event X (L z) (B z) (H z) (J z)) := by
  have v := (FnV.fixed (P.pointPC cfg ident.left ident.right.left ident.right.right.left
    ident.right.right.right).1).call ((cylD (RV.const X) s).cp (p.cp (k.cp j)))
  simp only [lo_cp,hi_cp] at v
  exact v

theorem occursD {I B J L H : Γ → N M} (X : Real M)
    (k : Num A I) (p : Num A B) (j : Num A J) (d : Num A L) (a : Num A H) :
    D A (fun z => P.Occurs X (I z) (B z) (J z) (L z) (H z)) := by
  let s := Num.norm (V.last A)
  let q := Num.norm (V.last A.up)
  have v := cfg.eventD X s.up q k.up.up j.up.up
  apply D.exN
  apply D.exN
  have y := (FnV.fixed (Reader.previousPC (o:=Null M) ident.left ident.right).1).call (k.up.up.cp q)
  simp only [lo_cp,hi_cp] at y
  apply D.and (y.eq p.up.up)
  exact (cfg.stampD X s.up q k.up.up j.up.up).and
    ((v.hi.lo.hi.hi.lo.eq d.up.up).and (v.hi.lo.hi.hi.hi.lo.eq a.up.up))

theorem stamp_eq (u : P.Stamp X s p k j) (v : P.Stamp X t p' k m)
    (hp : Reader.previous k p = Reader.previous k p') (a : i ≤ j) (b : i ≤ m) :
    P.event X s p k i = P.event X t p' k i := by
  have eq (r : N M) (l : r < k) : look p r = look p' r := by
    have y := congrArg (fun z => look z r) hp
    simp only [Reader.previous,look_tab (Lottery.look_in _) l] at y
    exact y
  rcases total s t with l|l
  · have v := cfg.copies (X:=X) (Y:=X) (fun _ _ => rfl) l s (refl _)
    exact v.atPoint (cfg.ready _) (cfg.ready _) u.1 eq a
  have v' := cfg.copies (X:=X) (Y:=X) (fun _ _ => rfl) (le_of_lt l) t (refl _)
  exact (v'.atPoint (cfg.ready _) (cfg.ready _) v.1 (fun r z => (eq r z).symm) b).symm

def entries (X : Real M) : Entries M where
  has := P.Occurs X
  graph := cfg.occursD X
  ordered := by
    rintro k _ j m _ _ _ _ l ⟨s,p,rfl,u,rfl,rfl⟩ ⟨t,p',eq,v,rfl,rfl⟩
    rw [cfg.stamp_eq u v eq.symm (refl _) (le_of_lt l)]
    exact v.2 j l
end Effective
end Engine
end Schedule.Replay
end MartinLR.Grid
