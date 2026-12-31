import MartinLR.Transfer.DataWindow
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

def limitAt (n : N M) := cp (lastWord n) (S (lastWord n))
def lineAt (m b : N M) := frame J O m (sample (lo b)) (sample (hi b))
def report (m : N M) :=
  let n := useRow J O m
  let b := limitAt n
  cp (stop J m) (cp n (cp (sigma b (lineAt J O m)) (tab b (lineAt J O m))))

def value (w : N M) (T U : Real M) :=
  let n := lo (hi w)
  look (hi (hi (hi w))) (cp (Cyl T n) (Cyl U n))

theorem length_bound (n : N M) (T U : Real M) :
    cp (Cyl T n) (Cyl U n)<limitAt n :=
  cp_lt (llt (monoL _ (level_le _ _ ⟨T,rfl⟩))
    (strictR _ (ltS.mpr (level_le _ _ ⟨U,rfl⟩))))

theorem limitPC (n : Computes o a) : Computes o (fun i => limitAt (a i)) :=
  (lastWordPC n).pair (lastWordPC n).succ

include y' key

theorem lineAtPC (m : Computes C.o a) (d : Computes C.o b) :
    Computes C.o (fun i => lineAt J O (a i) (b i)) :=
  framePC J O y' key m d.left d.right

theorem reportPC : Computes C.o (report J O) :=
  let n := usePC J O y'
  let b := limitPC n
  let e := lineAtPC J O y' key ident.left ident.right
  (stopPC J).pair (n.pair ((MartinLR.Weighted.sigmaPC (F:=lineAt J O) b e).pair
    (Computes.tab (r:=lineAt J O) b e)))

theorem value_eq (m : N M) (T U : Real M) :
    value (report J O m) T U=frame J O m T U := by
  simp only [value,report,hi_cp,lo_cp]
  rw [look_tab (lineAtPC J O y' key (kon m) ident).1 (length_bound _ _ _),lineAt,lo_cp,hi_cp]
  exact (frame_local J O y' m (agreeCyl (sample_mem _)) (agreeCyl (sample_mem _))).symm

theorem value_le (m : N M) (T U : Real M) :
    value (report J O m) T U≤report J O m := by
  simp only [value,report,hi_cp,lo_cp]
  let p := (lineAtPC J O y' key (kon m) ident).1
  rw [look_tab p (length_bound _ _ _)]
  exact ll (Bill.member p (length_bound _ _ _)) (ll (cpL _ _) (ll (cpR _ _) (cpR _ _)))

end Slots
end Book
end Visits
end MartinLR.Transfer
