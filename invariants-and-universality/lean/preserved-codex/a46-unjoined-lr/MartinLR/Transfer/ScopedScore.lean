import MartinLR.Transfer.Footprint
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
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

theorem through_at (g : portion J k c q j i≠0) (h : j<p) : Through J k c q p i :=
  earlier_trans (supported J g).2 (stretch_mono _ (split_before _ _ _ _ h))

include eq

theorem local_hit (h : Sees J k c q p T T') (d : i<J.last k)
    (g : Through J k c q p i) (b : ∀ j, Cut.mask C.K β j → Cut.mask C.K (cutOf c) j)
    (U : Real M) (w' : N M) :
    let O := J.observer B v v' y'
    O.clopen.hit ((J.board k).idAt i) w' (fill (Cut.mask C.K β) T U) ↔
    O.clopen.hit ((J.board k).idAt i) w' (fill (Cut.mask C.K β) T' U) := by
  intro O
  apply J.hit_local v v' y' eq d
  intro r t
  rw [after_eq J] at t
  rw [fill_bit (Cut.maskD _ _),fill_bit (Cut.maskD _ _)]
  split
  next o => exact h r ⟨i,d,g,t⟩ (b r o)
  rfl

theorem local_mass (h : Sees J k c q p T T') (d : i<J.last k)
    (g : Through J k c q p i) (b : ∀ j, Cut.mask C.K β j → Cut.mask C.K (cutOf c) j)
    (w' : N M) :
    let O := J.observer B v v' y'
    wordMass J O k β i w' T=wordMass J O k β i w' T' := by
  intro O
  unfold wordMass Schedule.score
  apply congrArg (Energy.mass _)
  funext u
  dsimp only
  exact congrArg (Grid.bit (M:=M)) (propext (local_hit J v v' y' eq h d g b u w'))

theorem local_prefix (h : Sees J k c q p T T') (d : i<J.last k)
    (g : Through J k c q p i) (n w' : N M) :
    let O := J.observer B v v' y'
    prefixMass J O k c n i w' T=prefixMass J O k c n i w' T' := by
  intro O
  unfold prefixMass Schedule.score
  apply congrArg (Energy.mass _)
  funext u
  dsimp only
  apply congrArg (Grid.bit (M:=M))
  apply propext
  apply exists_congr
  intro t
  exact and_congr (local_hit J v v' y' eq h d g (fun _ r => r) u t) Iff.rfl

theorem local_sampled (h : Sees J k c q p T T') (g : j<p)
    (b : ∀ j, Cut.mask C.K β j → Cut.mask C.K (cutOf c) j) (D : Real M) :
    let O := J.observer B v v' y'
    resampled J O D T k c q j β=resampled J O D T' k c q j β := by
  intro O
  apply sigma_eq (termIn J O _ _ _ _ _ _ _) (termIn J O _ _ _ _ _ _ _)
  intro i r
  by_cases t : portion J k c q j i=0
  · rw [t];grind
  rw [local_mass J v v' y' eq h r (through_at J t g) b]

theorem local_erased (h : Sees J k c q p T T') (g : j<p)
    (l : Cut.Limit C.K (cutOf c)) (D : Real M) (a : Fn M) :
    let O := J.observer B v v' y'
    erased J O a D T k c q j=erased J O a D T' k c q j := by
  intro O
  unfold erased ownMass
  rw [branchCut,←show upper C c (a j)=hi (pred (C.δ (Walk.key c (a j)))) from rfl,local_sampled J v v' y' eq h g (Cut.sub C.order (picked l (a j)).2.1),
    local_sampled J v v' y' eq h g (fun _ r => r)]

theorem local_avg (h : Sees J k c q p T T') (g : j<p) (n w' : N M) :
    let O := J.observer B v v' y'
    avg J O k c q n j w' T=avg J O k c q n j w' T' := by
  intro O
  have f (T) : Inside (fun i => portion J k c q j i * prefixMass J O k c n i w' T) :=
    let i := Num.norm (V.root M)
    graph_exists (timesD (portionD J k c q (Num.const j) i)
      (prefixD J O k c i (Num.const n) (Num.const w') (RV.const T)))
  apply sigma_eq (f T) (f T')
  intro i r
  by_cases t : portion J k c q j i=0
  · rw [t];grind
  rw [local_prefix J v v' y' eq h r (through_at J t g)]

end Book
end Visits
end MartinLR.Transfer

