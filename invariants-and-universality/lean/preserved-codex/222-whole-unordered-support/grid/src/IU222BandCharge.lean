import IU222ActualRank
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

open Likelihood

def sixteen (M : Model.{u}) := twice (eight M)
theorem val_four (M : Model.{u}) : num (four M) = 4 := by
  simp only [four,twice,nadd,n1]; grind
theorem val_sixteen (M : Model.{u}) : num (sixteen M) = 16 := by
  simp only [sixteen,eight,twice,nadd,val_four]; grind

theorem off_band (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (b : ¬inBand P X Y o d j r) (v : weighted (four M) (pow d) ≤ z) (l : 0 < z) :
    let R := actual P X Y o d z j r
    Decode.square z ≤ weighted (sixteen M)
      (Decode.square (Decode.gap (weighted (pow d) R) z)) := by
  intro R
  have u : (4:Z M) * num (pow d) ≤ num z := by
    have t := nle.mpr v; rwa [nweight,val_four] at t
  have q : 0 ≤ num z := nn z
  have e : 4*num (pow d)*num R ≤ 3*num z ∨ 2*num z ≤ num (pow d)*num R := by
    by_cases w : Part P X Y (X r) (Y r) (baseAt o d j) d 1 (twice (pow d))
    · have g : Part P X Y (X r) (Y r) (baseAt o d j) d (S 1) (pow d) :=
        byContradiction fun h => b (.inr ⟨w,h⟩)
      have a : weighted (S 1) z < weighted R (pow d) :=
        (split_lt _ _).resolve_right fun h => actual_upper p x y o d z j r (above_down g l h)
      have c := nltZ.mpr a; rw [wt_two,nadd,nweight] at c
      right; grind
    left
    rcases casesN R with h|⟨a,h⟩
    · rw [h,n0]; grind
    have c : a < actual P X Y o d z j r := by change a < R; rw [h]; exact next _
    have t : weighted a (twice (pow d)) < weighted 1 z :=
      (split_lt _ _).resolve_right fun g => w (above_down (actual_lower p x y c)
        (tll (pow_pos _) (leP _ _)) g)
    have m := nltZ.mpr t; rw [twice,nweight,nadd,one_mul] at m
    rw [h,ns]; grind
  apply nle.mp
  rw [nweight,val_sixteen,Switch.δ_gap,Switch.δ,nweight,Decode.square,nweight]
  rcases e with t|t
  · have u := mul_nonneg (show 0 ≤ 3*num z-4*num (pow d)*num R by grind)
      (show 0 ≤ 5*num z-4*num (pow d)*num R by grind)
    grind
  have u := mul_nonneg (show 0 ≤ 4*num (pow d)*num R-5*num z by grind)
      (show 0 ≤ 4*num (pow d)*num R-3*num z by grind)
  grind

def violation (P : Real M → Prop) (X Y : Real M → Real M) (o d j : N M) (r : Real M) :=
  if inBand P X Y o d j r then (0:N M) else 1

theorem violationD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d : N M) : Indices M (violation P X Y o d) :=
  fun j r => Num.cond (inBandD p x y o d j r) (Num.const _) (Num.const _)

theorem violation_price (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : Chart d g) (o j : N M) (r : Real M)
    (v : weighted (four M) (pow d) ≤ z) (l : 0 < z) :
    weighted (violation P X Y o d j r) (Decode.square z) ≤
      weighted (booked P X Y o d g z j r) (sixteen M) := by
  unfold violation
  by_cases b : inBand P X Y o d j r
  · rw [ite_eq_left b,wt_zero]; exact zle _
  have c : cold P X Y o d j r := fun h =>
    b (.inl ((high_part _ _ _ _ _ _ _ _).mp h))
  rw [ite_eq_right b,one_mul,wt_comm _ (sixteen M),booked,ite_eq_left c]
  apply ll (off_band p x y b v l)
  apply wt_monoR
  obtain ⟨i,u,h⟩ := (w.2.2 (digitWord o d j (X r))).mp ⟨_,rfl⟩
  unfold actual risk fineCost
  rw [← h]
  exact ll (tally_entry (errorD (pageD p x y o w z j) (pow d) z) u r) (leP _ _)

end Stopping
end IU222FO.Decode
