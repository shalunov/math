import Directed.Variation
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {E H₀ : N M → Real M → Prop} {v L r : N M}
variable {n₁ n₂ n₃ n₄ : Γ → N M}

theorem share_move (E : N M → Real M → Prop) (i L r : N M) (a : Agree X Y m) :
    share E i X m L r = share E i Y m L r := by
  unfold share amt
  apply congrArg (fun p => size p L)
  funext x
  apply propext
  exact and_congr_left' ⟨fun h d l => (a d l).symm.trans (h d l),
    fun h d l => (a d l).trans (h d l)⟩

theorem share_branch (E : N M → Real M → Prop) (i L : N M)
    (a : Agree X Y m) (b : bit Y m = r) :
    share E i X m L r = amt (E i) Y (S m) L := by
  unfold share amt
  apply congrArg (fun p => size p L)
  funext x
  apply propext
  constructor
  · rintro ⟨u,p,w⟩
    refine ⟨fun t l => ?_,w⟩
    rcases ltS.mp l with rfl|z
    · exact b.trans p.symm
    exact (a t z).symm.trans (u t z)
  rintro ⟨u,w⟩
  exact ⟨fun t l => (a t l).trans (u t (IU823FO.trans l (next _))),
    (u m (next _)).symm.trans b,w⟩

theorem gap_move (E H₀ : N M → Real M → Prop) (i L ω : N M) (a : Agree X Y m) :
    gapAt E H₀ i L ω X m = gapAt E H₀ i L ω Y m := by
  unfold gapAt
  rw [share_move _ _ _ _ a,share_move _ _ _ _ a,share_move _ _ _ _ a,share_move _ _ _ _ a]

theorem variation_move (g : ChoiceDef M E) (h : ChoiceDef M H₀) (i L ω : N M) (a : Agree X Y m) :
    variation E H₀ i L ω X m = variation E H₀ i L ω Y m := by
  revert a
  apply IU823FO.D.ind (r:=fun m => Agree X Y m →
    variation E H₀ i L ω X m = variation E H₀ i L ω Y m) _ _ _ m
  · let n := Num.norm (V.root M)
    have t (x : Real M) := variationD g h (Num.const i) (Num.const L) (Num.const ω) (RV.const x) n
    exact (agreeD (RV.const _) (RV.const _) n).imp ((t X).eq (t Y))
  · intro _
    rw [variation_zero g h,variation_zero g h]
  intro n ih y
  have b := y.mono (le_of_lt (next _))
  rw [variation_s g h,variation_s g h,ih b,gap_move _ _ _ _ _ b]

theorem variation_lower (g : ChoiceDef M E) (h : ChoiceDef M H₀) (i L ω : N M)
    (X : Real M) (m : N M) : 2*ω ≤ variation E H₀ i L ω X m := by
  have b : 2*ω = ev ω := by unfold ev;rw [plus_eq];grind
  apply IU823FO.D.ind (r:=fun m => 2*ω ≤ variation E H₀ i L ω X m) _ _ _ m
  · exact (Num.const _).le (variationD g h (Num.const _) (Num.const _) (Num.const _)
      (RV.const _) (Num.norm (V.root M)))
  · rw [variation_zero g h,b];exact refl _
  intro n u
  rw [variation_s g h]
  exact ll u (leP _ _)

theorem variation_push (g : ChoiceDef M E) (h : ChoiceDef M H₀)
    (i L ω : N M) (a : Agree X Y m) :
    variation E H₀ i L ω Y (S m) = variation E H₀ i L ω X m + gapAt E H₀ i L ω X m := by
  rw [variation_s g h,variation_move g h _ _ _ a,gap_move _ _ _ _ _ a];rfl

end Predictor

end Directed
