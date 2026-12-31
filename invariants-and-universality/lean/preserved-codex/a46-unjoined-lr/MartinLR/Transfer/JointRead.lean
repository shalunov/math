import MartinLR.Transfer.ActualSeries
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Joint
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
variable {T₀ T₁ T₂ : N M → Real M}
open IU8114.Finite

def stamp (R : Real M) (m : N M) :=
  let u := L.read (cp m (Cyl R (L.len m)))
  if u<L.len m then u else 0
def sign (R : Real M) (m : N M) := IU823FO.bit R (L.pos m)
def ticket (R T : Real M) (m : N M) := value (stamp L R m) T T

theorem small (R : Real M) (m : N M) : stamp L R m≤L.len m := by
  dsimp only [stamp]
  split
  · exact le_of_lt (by assumption)
  exact zle _

theorem correct (h : E T) (a : Implements (join d₁ T) e₁ f) : stamp L T=f := by
  funext m
  obtain ⟨b,p⟩ := L.reports T h f a m
  dsimp only [stamp]
  rw [p _ (refl _),ite_eq_left b]

theorem stamp_local (p : Agree T U (L.len m)) : stamp L T m=stamp L U m := by
  rw [stamp,stamp,cyl_eq p]

theorem right_le (d : N M) : hi d≤d := ll (cpR (lo d) _) (.inl (full_pair d))

theorem value_local (w : N M) (h : w≤n) (p : Agree T U n) :
    value w T T=value w U U := by
  dsimp only [value]
  rw [cyl_eq (p.mono (ll (lo_le _) (ll (right_le _) h)))]

theorem ticket_local (h : Agree T T' (L.len m)) (p : Agree U R₀ (L.len m)) :
    ticket L T U m=ticket L T' R₀ m := by
  rw [ticket,ticket,stamp_local L h,value_local _ (small L T' m) p]

theorem stampPC (r : Accessible (IU823FO.bit d₁) T₀) (m : Computes (IU823FO.bit d₁) a) :
    Computes (IU823FO.bit d₁) (fun i => stamp L (T₀ i) (a i)) :=
  let s := L.lenPC.ap m
  let b := L.readPC.ap (m.pair (r.cylinder s))
  (Check.lt b s).choose b (kon 0)

theorem bitPC (r : Accessible o T₀) (m : Computes o a) :
    Computes o (fun i => IU823FO.bit (T₀ i) (a i)) :=
  (Computes.ap r (ident.pair m)).cong fun _ => by rw [lo_cp,hi_cp]

theorem signPC (r : Accessible (IU823FO.bit d₁) T₀) (m : Computes (IU823FO.bit d₁) a) :
    Computes (IU823FO.bit d₁) (fun i => sign L (T₀ i) (a i)) :=
  bitPC r (L.posPC.ap m)

theorem ticketPC (r : Accessible (IU823FO.bit d₁) T₀) (t : Accessible (IU823FO.bit d₁) T₁)
    (m : Computes (IU823FO.bit d₁) a) :
    Computes (IU823FO.bit d₁) (fun i => ticket L (T₀ i) (T₁ i) (a i)) :=
  let w := stampPC L r m
  let q := t.cylinder w.right.left
  w.right.right.right.look (q.pair q)

theorem signIn (T : Real M) : Inside (sign L T) :=
  graph_exists (IU821FO.bitD (RV.const T)
    ((FnV.fixed L.posPC.1).call (Num.norm (V.root M))))

theorem signAt (T : Real M) : Computes (IU823FO.bit (join d₁ T)) (sign L T) := by
  have r : Computes (IU823FO.bit (join d₁ T)) (IU823FO.bit T) := join_r d₁ T
  exact r.ap (Computes.trans (join_l d₁ T) L.posPC)

end Joint

end Slots
end Book
end Visits
end MartinLR.Transfer
