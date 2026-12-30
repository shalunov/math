import FirstJump.Internal.Estimates.Charge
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


theorem paid (s : ∀ x, Majorants.Internal.Family E lev (β x) (G x))
    (b : InModel β) (v : L2.Graph G) (e : Inside row)
    (y : m = plus (pos (plan (L2.grid G row)) d) j)
    (g : q.l ≤ r) (l : S (plus q.k k) ≤ ev m)
    (p : (plane r m X).mean (L2.grid G row) n x q d ≤ Dyad.unit (S k)) :
    Thin (drawn (fair r) (fair m) (faceTrial E β G row n d q x X r m)) (plus q.k k) := by
  have h : Cells (faceTrial E β G row n d q x X r m) := face_cells b v e g
  have c : GridDef (L2.grid G row) := L2.grid_def v e
  have u : Matrix ((plane r m X).cellSum (L2.grid G row) n x d) :=
    fun i j => Frame.cellD c (planeLegal g m X) x n (Num.const d) i j
  apply four_lanes h face_local
  exact sample_finish _ _ _ y rfl rfl l _ (area_bound (h.total _)
    (u.select' (fair r) (fair m) q) (fun i j _ _ => trial_charge s c y h i j)) p

theorem plane_pair (y : Real M) (g : (plane r m X).D (lane 0 y)) :
    Agree (pairAt r m X (Grid.digit (fair r) (lane 0 y)) (Grid.digit (fair m) (lane 1 y)))
      (input X y) (ev m) := by
  apply join_agree _ (point_eq _ _)
  let z := (sheet r m).center X
  let a := point (fair r) (Grid.digit (fair r) (lane 0 y))
  have z' : Agree z X r := point_eq _ _
  have d : Agree a (lane 0 y) r := point_eq _ _
  have w : steady m r z (lane 0 y) := g
  have v : steady m r z a := steady_swap (fun _ _ => rfl) (fun _ h => (d _ h).symm) w
  have u : (plane r m X).v a = Grid.digit (fair m) (action X (lane 0 y)) := by
    change decode (fair r) (fair m) (action z) a = _
    rw [decode_exact _ _ _ (show resolves (action z) m r a from
      fun b h => v b z h (fun _ _ => rfl))]
    exact (Grid.digit_iff _ (Grid.digit_get _ _).1 _).mpr
      ((cyl_eq (v _ _ d z')).trans (Grid.digit_get (fair m) (action X (lane 0 y))).2.symm)
  rw [u]
  exact point_eq _ _

theorem transfer_face (c : GridDef (L2.grid G row))
    (g : q.l ≤ r) (l : q.k ≤ m) (a : d ≤ m)
    (j : pos (plan (L2.grid G row)) d ≤ r) (k : pos (plan (L2.grid G row)) d ≤ m)
    (y : Real M) (o : (plane r m X).D (lane 0 y))
    (h : finiteClaim E β (fun z => Chart.record (G z)) (plan (L2.grid G row)) row n q x X d y) :
    drawn (fair r) (fair m) (faceTrial E β G row n d q x X r m) y := by
  have t := (planeLegal g m X).decode
  have u := point_eq (fair r) (lane 0 y)
  have i := point_eq (fair m) (lane 1 y)
  have v := point_eq (fair m) (lane (S 1) y)
  refine ⟨t.localD _ _ (fun _ b => (u _ b).symm) o,?_,?_⟩
  · unfold Selector.Hit
    rw [Selector.respects (u.mono g),cyl_eq (i.mono l)]
    exact h.1
  have z := stage_local (d:=d) (clock c) (x:=x) (y:=x)
    (fun _ _ => rfl) (join_agree (u.mono j) (v.mono k))
  unfold Fiber
  dsimp only
  rw [z]
  apply trialL _ _ _ _ m _ _ (show Agree (join (input X y) (die y)) _ m from
    (join_agree (n:=m) (fun b l => (plane_pair y o b (tll l (leP _ _))).symm)
      (fun _ _ => rfl)).mono (leP _ _))
  exact trial_mono a (fun _ _ t => t) _ h.2

end FirstJump.Internal.Estimates
