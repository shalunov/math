import IU222LayerCore
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M}
    {T U : N M → Real M → Prop} {i j w a b c d : N M} {r : Real M}

def expectedJump (P : Real M → Prop) (X Y Z : Real M → Real M) (i o d b : N M) :=
  predictable P X Y (stepSquare (digitRanks P X Y (Indexed Y Z) i b o d)) o d b (square b)

theorem expectedJumpD (h : ChangeData P X Y Z) (i o d b : N M) :
    Indices M (expectedJump P X Y Z i o d b) :=
  predictableD h.domain h.input h.left
    (stepSquareD (digitRanksD h.domain h.input h.left (indexTests h) i b o d)) o d b (square b)

def OrderedJumps (P : Real M → Prop) (X Y Z : Real M → Real M) :=
  FibreOrder P X Y (digitTest X) (allJumps P X Y (Indexed Y Z))

theorem ordered_jumps (ad : AD M) (h : ChangeData P X Y Z) :
    AE M (OrderedJumps P X Y Z) :=
  fibre_order ad h.domain h.input h.left (digitTests h.input)
    (allJumpsD h.domain h.input h.left (indexTests h))

def loss (M : Model.{u}) := weighted (eight M) (roundLoss M)

theorem branch_charge (h : ChangeData P X Y Z) (w : SignalD M W) (g : P r)
    (l : 0 < b) (e : OrderedJumps P X Y Z r) (v : Updates P X Y Z W r)
    (o j : N M) {u : N M} (a : Level d u)
    (s : Reading P X Y (Indexed Y Z) (readIndex Y Z r) (Cyl (X r) (baseAt o d j)) r 1 (S 1)) :
    weighted (scoreGap P X Y W o d b j u r) b ≤
      plus (weighted (eight M) (expectedJump P X Y Z (readIndex Y Z r) o d b j r))
        (weighted (loss M) (square b)) := by
  have t := updates_slot v g o j a
  have α := grid_half h.domain h.input h.left (indexTests h) l s
  have q := reading_grid h.domain h.input h.left (digitTests h.input)
    (digitQuery o d j u) (Cyl (X r) (baseAt o d j)) b r
  have k := product_gap l t.1 t.2 q (reading_grid h.domain h.input h.left (indexTests h) _ _ b r)
    (reading_grid h.domain h.input h.left (bothTestsD (indexTests h) (digitTests h.input)) _ _ b r)
    (reading_grid h.domain h.input h.left (indexTests h) _ _ b r)
    (reading_grid h.domain h.input w (digitTests h.input) _ _ b r)
  exact charged_change _ _ _ _ _ l q.2 α k
    (slot_charge h.domain h.input h.left (indexTests h) e g (readIndex Y Z r) o b j a)

theorem row_charge (h : ChangeData P X Y Z) (w : SignalD M W) (g : P r)
    (l : 0 < b) (e : OrderedJumps P X Y Z r) (v : Updates P X Y Z W r)
    (o j : N M) {f : Fn M} (a : Chart d f)
    (s : Reading P X Y (Indexed Y Z) (readIndex Y Z r) (Cyl (X r) (baseAt o d j)) r 1 (S 1)) :
    weighted (rowGap P X Y W o d b f j r) b ≤
      plus (weighted (expectedJump P X Y Z (readIndex Y Z r) o d b j r) (weighted (pow d) (eight M)))
        (weighted (weighted (pow d) (loss M)) (square b)) := by
  let J := expectedJump P X Y Z (readIndex Y Z r) o d b
  let F := fun i => scoreGap P X Y W o d b j (f i)
  have u : Indices M F := fun i r =>
    scoreGapD h.domain h.input h.left w o d (Num.const b) (Num.const j) ((FnV.fixed a.1).call i) r
  have z : Indices M (fun _ => J j) := fun _ r => expectedJumpD h _ _ _ _ (Num.const _) r
  have k := tally_scale (F:=F) (G:=fun _ => J j) (a:=b) (b:=eight M)
    (c:=weighted (loss M) (square b)) u z (pow d) r (fun i y => by
      rw [wt_comm (J j r)]; exact branch_charge h w g l e v o j (chart_level a y) s)
  have const (n : N M) : tally (fun _ => J j) n r = weighted n (J j r) := by
    apply D.ind (r:=fun m => tally (fun _ => J j) m r = weighted m (J j r)) _ _ _ n
    · let q := Num.norm (V.root M)
      exact (tallyD (J:=fun _ => J j) z q (RV.const _)).eq (weightedD q (Num.const _))
    · rw [tally_zero (J:=fun _ => J j) z,wt_zero]
    intro m t
    rw [tally_s (J:=fun _ => J j) z,t,wt_s]
  rw [const,wt_comm (pow d) (J j r),wt_assoc,← wt_assoc (pow d)] at k
  exact k

end IU222FO.Decode
