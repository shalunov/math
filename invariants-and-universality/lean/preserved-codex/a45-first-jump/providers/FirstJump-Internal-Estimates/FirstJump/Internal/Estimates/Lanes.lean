import FirstJump.Internal.Estimates.Draw
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}

open RR.Internal RR.Internal.Listing
variable {R U b : N M} {cr : Coins R} {cu : Coins U}
  {F : N M → N M → N M → Real M → Prop}
  {I J K L : Γ → N M}

variable {g : Lottery.Grid (three M) U}

def allWidth (cr : Coins R) (cu : Coins U) :=
  plus cr.width (plus cu.width (ev cu.width))

theorem three_volume (cr : Coins R) (cu : Coins U) :
    times (volume U (three M)) R = pow (allWidth cr cu) := by
  have v : volume U (three M) = times U (times U U) := by
    change iter 1 _ (S (S 1)) = _
    rw [iter_succ _ (vol_step U),iter_succ _ (vol_step U)]
    exact congrArg (fun z => times U (times U z)) (oneVolume _)
  rw [v,times_comm]
  have h (a b : N M) : times (pow a) (pow b) = pow (plus a b) := by
    rw [mul_pow,pow,pow,stretch_assoc,stretch_swap]
  have y : times U U = times (pow cu.width) (pow cu.width) :=
    (congrArg (fun a => times a U) (coins_eq cu)).trans (congrArg (times _) (coins_eq cu))
  rw [y,h]
  calc
    _ = times (pow cr.width) (times (pow cu.width) (pow (plus cu.width cu.width))) :=
      (congrArg (fun a => times a _) (coins_eq cr)).trans
        (congrArg (times _) (congrArg (fun a => times a _) (coins_eq cu)))
    _ = _ := by rw [h,h];rfl

theorem four_lanes (d : Cells F) (h : ∀ i j a, Local cu.width (F i j a))
    (p : stretch (norm₁ R U (tallyCells cu F)) b ≤ pow (allWidth cr cu)) :
    Thin (drawn cr cu F) b := by
  obtain ⟨g⟩ := has_grid (three M) U
  let l := Grid.blockDepth cr cu (three M)
  have w (s i y) (_ : s < volume U (three M)) (_ : i < R) (e : g.readsSeeds cr cu s i y) :
      drawn cr cu F y ↔ draws cu F g s i := by
    have v : Grid.digit cr (lane 0 y) = i := e.1
    have z := e.2 (S 1) (low₂ _)
    unfold drawn draws die
    rw [v,show Grid.digit cu (lane 1 y) = g.get s 0 from e.2 0 (low₀ _),e.2 1 (low₁ _),←z]
    have u := point_eq cu (lane (S (S 1)) y)
    exact ⟨h _ _ _ _ _ (fun _ j => (u _ j).symm),h _ _ _ _ _ u⟩
  have u : Local l (drawn cr cu F) := by
    intro x y e a
    obtain ⟨s,i,t,r,f⟩ := g.read_exists cr cu x
    exact (w _ _ y t r (g.read_local cr cu t r (refl l) x y e f)).mpr ((w _ _ x t r f).mp a)
  apply Reading.clopen_thin (d.drawnD _ _) u
  have z : drawn cr cu F = g.cylinders cr cu (draws cu F g) := by
    funext y
    apply propext
    constructor
    · intro v
      obtain ⟨s,i,t,r,f⟩ := g.read_exists cr cu y
      exact ⟨s,i,t,r,(w _ _ y t r f).mp v,f⟩
    rintro ⟨s,i,t,r,v,f⟩
    exact (w _ _ y t r f).mpr v
  rw [z,g.cylinder_size cr cu (refl l) (area_card (d.drawsD cu g) _ _),
    Grid.cylinder_total cr cu (refl l),three_volume cr cu,←times_shift]
  exact Grid.scaled_mono (ll (stretch_mono b (draw_le d cu R g)) p) _

end FirstJump.Internal.Estimates
