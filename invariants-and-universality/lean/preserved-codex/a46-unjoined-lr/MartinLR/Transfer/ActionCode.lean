import MartinLR.Transfer.SlotWindow

/-! A nonzero slot code stores group, draw number, interval and trial.
The default zero denotes an unused slot. -/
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

def tag (q j l z i : N M) := cp q (cp j (cp l (cp z i)))
def group (d : N M) := lo d
def draw (d : N M) := lo (hi d)
def level (d : N M) := lo (hi (hi d))
def place (d : N M) := lo (hi (hi (hi d)))
def trial (d : N M) := hi (hi (hi (hi d)))
def Matches (T : Real M) (m d : N M) :=
  ActionAt J O T m (group d) (draw d) (level d) (place d) (trial d)
def code (T : Real M) (m : N M) := IU823FO.pick 0 (Matches J O T m)

theorem full_tag (d : N M) :
    tag (group d) (draw d) (level d) (place d) (trial d)=d := by
  simp only [tag,group,draw,level,place,trial,full_pair]

theorem isMatch (h : ActionAt J O T m q j l z i) :
    Matches J O T m (tag q j l z i) := by
  simpa only [Matches,tag,group,draw,level,place,trial,lo_cp,hi_cp] using h

theorem sole (h : Matches J O T m d) (w : Matches J O T m u) : d=u := by
  obtain ⟨q,j,l,z,i⟩ := unique J O h w
  exact (full_tag d).symm.trans (by rw [q,j,l,z,i,full_tag])

theorem assigned (h : Matches J O T m d) : d=code J O T m :=
  (pick_iff _ _ _).mpr (.inl ⟨h,fun _ b => sole J O b h⟩)

theorem read (h : ActionAt J O T m q j l z i) :
    code J O T m=tag q j l z i := (assigned J O (isMatch J O h)).symm

theorem absent (h : ¬happens J O T m) : code J O T m=0 :=
  ((pick_iff _ _ _).mpr (.inr ⟨rfl,fun ⟨_,w,_⟩ => h ⟨_,_,_,_,_,w⟩⟩)).symm

theorem present (h : happens J O T m) : Matches J O T m (code J O T m) := by
  obtain ⟨_,_,_,_,_,w⟩ := h
  rw [read J O w]
  exact isMatch J O w

theorem active_iff : code J O T m≠0 ↔ happens J O T m := by
  refine ⟨fun q => Classical.byContradiction (fun h => q (absent J O h)),?_⟩
  intro h w
  have a : 0<group (code J O T m) := (present J O h).1.1
  rw [w,group,lo_zero] at a
  exact ir _ a

include y'

theorem codePC (v₀ : Computes C.o a) (m : Computes C.o b) :
    Computes C.o (fun z => code J O (sample (a z)) (b z)) := by
  let Q := fun z d => ¬(happens J O (sample (a z)) (b z) ∧
    ¬Matches J O (sample (a z)) (b z) d)
  have p := happensPC J O y' v₀ m
  have v : Check C.o (fun z => Q (lo z) (hi z)) :=
    ((p.pre ident.left).both (actionPC J O y' (v₀.ap ident.left) (m.ap ident.left)
      ident.right.left ident.right.right.left ident.right.right.right.left
      ident.right.right.right.right.left ident.right.right.right.right.right).neg).neg
  obtain ⟨f,g,w⟩ := choose_check (P:=Q) v
    (fun _ => ⟨_,fun h => h.2 (present J O h.1)⟩)
  apply (p.choose g (kon 0)).cong
  intro z
  split
  next h => exact assigned J O (Classical.byContradiction (fun u => w z ⟨h,u⟩))
  next h => exact (absent J O h).symm

theorem stable (h : same J O n T U) (l : m≤n) :
    code J O T m=code J O U m := by
  have t : Matches J O T m=Matches J O U m := by
    funext a
    exact propext ⟨persists J O y' h l,
      persists J O y' (show same J O n U T from fun i w => (h i w).symm) l⟩
  rw [code,code,t]

end Slots
end Book
end Visits
end MartinLR.Transfer
