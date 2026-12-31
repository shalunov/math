import MartinLR.Transfer.TrialShort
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

open CDF.Kernel

variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}
open CDF.Kernel.Mesh

include eq in
theorem fixed_cost (key : Computes C.o (IU823FO.bit C.K))
    (d : Usable J k c (lo x) l z) (f : AtCall J k c x t)
    (lim : Cut.Limit C.K (cutOf c))
    (b : Spaced s (Schedule.lanes (plan c (lo x)).s) (Chunks.offset c (lo x)))
    (u : span J (J.observer B v v' y').width k≤p) (X₀ : Real M) (σ m : N M) :
    let O := J.observer B v v' y'
    let q := lo x
    Thin (fun Y => Short J O k c x t l z s p σ m (fill (hold p) X₀ Y)) (6*(plan c q).s) := by
  intro O q
  let N := (plan c q).s
  let E := fun Y => Short J O k c x t l z s p σ m (fill (hold p) X₀ Y)
  obtain ⟨G,e⟩ := coins_at (extentAt J O k c q p m)
  have D : Region M E := fun a => shortD J O y' key k c x t l z s p σ m
    (fillD (holdD p) (RV.const _) a)
  have L : Local G.width E := by
    intro R R' a
    rw [e] at a
    apply shortL J O y' key k c x t l z s p σ m
    intro j l
    rw [fill_bit (holdD p),fill_bit (holdD p),a j l]
  apply Register.small_event G D L
  let V := fun (_ : IU823FO.N M) r i y => mark J O k c x t l z s p σ m r i (sourceAt p G X₀ y)
  have A : Trial.Data V := real_data J O y' key k c x t l z s p σ m G X₀
  have U : Ample J O k c q p (Schedule.lanes N) m G.width := by
    rw [e]
    exact wide J O u c q m
  have M₀ := Trial.bound_trials (s:=N) (l:=pow (extentAt J O k c q p m)) (leQ _ _) A
    (fun _ _ r _ => experiment J v v' y' eq d f lim b U X₀ r (signs σ)
      (fun i y => A (Num.const 0) (Num.const r) i y))
  have j : (fun i => E (Energy.point G i)) = Trial.Miss V N := by
    funext i
    unfold E Short
    rw [trial_size]
    apply propext
    exact ⟨fun h => ⟨0,pow_pos _,h⟩,fun ⟨_,_,r⟩ => r⟩
  rwa [j]

end Book
end Visits
end MartinLR.Transfer
