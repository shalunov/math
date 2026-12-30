import FirstJump.Internal.Estimates.Plane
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
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}
open RR.Internal RR.Internal.Cubical

variable {r m j : N M}
open FirstJump.Coding.Internal (plan)


theorem trial_charge (s : ∀ x, Majorants.Internal.Family E lev (β x) (G x))
    (c : GridDef (L2.grid G row))
    (y : m = plus (pos (plan (L2.grid G row)) d) j)
    (f : Cells (faceTrial E β G row n d q x X r m)) (i u : N M) :
    stretch (tallyCells (fair m) (faceTrial E β G row n d q x X r m) i u) m ≤
      plus (stretch (select (fair r) (fair m) q
        ((plane r m X).cellSum (L2.grid G row) n x d) i u) j) (pow m) := by
  let H := L2.grid G row
  let t := plane r m X
  let P := faceTrial E β G row n d q x X r m i u
  have miss (g : ∀ a z, ¬P a z) : tallyCells (fair m)
      (faceTrial E β G row n d q x X r m) i u = 0 := by
    have h : (fun a => size (P a) m) = fun _ => 0 := funext fun a => zero_iff_miss (g a) _
    change sigma (pow m) (fun a => size (P a) m) = 0
    rw [h]
    exact (show sigma (pow m) (fun _ => 0) = stretch 0 m from sum_const _ _).trans
      (zero_stretch _)
  by_cases a : t.D (point (fair r) i)
  case neg =>
    rw [miss (fun _ _ w => a w.1),zero_stretch]
    exact zle _
  by_cases k : q.Hit (point (fair r) i) (point (fair m) u)
  case neg =>
    rw [miss (fun _ _ w => k w.2.1),zero_stretch]
    exact zle _
  let idx := Grid.digit (fair (ev m)) (pairAt r m X i u)
  let v := column H d n (ev m) idx x (point (fair r) i)
  have h : Measured v := column_measured c _ _ _ _ _ _
  have w : Window (pos (plan H) d) v := column_window c _ _ _ _ _ _
  have l : Inside (fun a => size (P a) m) :=
    graph_exists (f.size' (Num.const _) (Num.const _) (Num.norm (V.root M)) _)
  have e := sum_bound (e:=0) (m:=m) (r:=m) (j:=0) l (measured_in (fair m) h)
  have z : ∀ a, a < pow m → stretch (size (P a) m) m ≤
      plus (stretch (v (point (fair m) a)) 0) (pow 0) := by
    intro b _
    rw [stretch_zero]
    apply ll (stretch_mono _ (size_mono
      (P:=P b) (fun z => f (Num.const i) (Num.const u) (Num.const b) z)
      (fiberR E (β (vd (plan H) d x (join (point (fair r) i) (point (fair m) b))))
        (Chart.record (G (vd (plan H) d x (join (point (fair r) i) (point (fair m) b)))))
        (row n) m (pairAt r m X i u)) m (fun _ v => v.2.2)))
    rw [show pow (0:N M) = 1 from stretch_zero _]
    exact reduced s row _ _ _ _
  have b := e z
  rw [stretch_zero,zp] at b
  have z' : mass (fair m) v = stretch (mass (fair (pos (plan H) d)) v) j := by
    exact (congrArg (fun m => mass (fair m) v) y).trans (padded h w j)
  unfold select
  rw [ite_eq_left k,Frame.cell_eq]
  erw [ite_eq_left a]
  exact ll b (monoL _ (.inl z'))

end FirstJump.Internal.Estimates
