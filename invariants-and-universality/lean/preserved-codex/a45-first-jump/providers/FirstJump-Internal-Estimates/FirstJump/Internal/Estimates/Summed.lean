import FirstJump.Internal.Estimates.Lanes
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

variable {m p e r j : N M} {a c : Fn M} {f G : N M → N M → N M}

theorem padded {v : Real M → N M} (h : Measured v) (w : Window p v) (j : N M) :
    mass (fair (plus p j)) v = stretch (mass (fair p) v) j := by
  have u : Window (plus p j) v := fun x y t => w x y (t.mono (leP _ _))
  rw [block_mass h u]
  unfold RR.Internal.Listing.Lottery.Shift.Energy.mass
  rw [←sigma_stretch (measured_in (fair p) h)]
  apply congrArg (sigma _)
  funext i
  have k : (fun k => v (combine p j i k)) = fun _ : N M => v (point (fair p) i) :=
    funext fun k => (w _ _ (ext_pre _ _ _ _)).symm
  rw [k]
  exact sum_const _ _

theorem sum_bound (v : Inside a) (w : Inside c)
    (u : ∀ i, i < pow r → stretch (a i) m ≤ plus (stretch (c i) j) (pow e)) :
    stretch (sigma (pow r) a) m ≤ plus (stretch (sigma (pow r) c) j) (pow (plus e r)) := by
  have l : Inside (fun i => stretch (a i) m) :=
    graph_exists (stretchD ((FnV.fixed v).call (Num.norm (V.root M))) (Num.const _))
  have s : Inside (fun i => stretch (c i) j) :=
    graph_exists (stretchD ((FnV.fixed w).call (Num.norm (V.root M))) (Num.const _))
  have t : Inside (fun _ => pow e) := graph_exists (Num.const _)
  have d : Inside (fun i => plus (stretch (c i) j) (pow e)) :=
    graph_exists (((FnV.fixed s).call (Num.norm (V.root M))).add (Num.const _))
  have z := sigma_mono l d u
  rw [sigma_add s t,sigma_stretch v,sigma_stretch w] at z
  rw [show pow (plus e r) = stretch (pow e) r from stretch_assoc 1 e r]
  erw [show sigma (pow r) (fun _ => pow e) = stretch (pow e) r from sum_const _ _] at z
  exact z

theorem area_bound (v : Matrix f) (w : Matrix G)
    (u : ∀ i l, i < pow r → l < pow m →
      stretch (f i l) m ≤ plus (stretch (G i l) j) (pow m)) :
    stretch (norm₁ (pow r) (pow m) f) m ≤ plus
      (stretch (norm₁ (pow r) (pow m) G) j) (pow (plus r (ev m))) := by
  have z := sum_bound (r:=m) (e:=plus m r) (m:=m) (j:=j)
    (Matrix.total v.flip (pow r)) (Matrix.total w.flip (pow r))
    (fun l a => sum_bound (r:=r) (e:=m)
      (Matrix.row (f:=fun j i => f i j) v.flip l)
      (Matrix.row (f:=fun j i => G i j) w.flip l)
      (fun i d => u i l d a))
  rw [comm m r,add_assoc] at z
  exact z

end FirstJump.Internal.Estimates
