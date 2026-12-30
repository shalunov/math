import FirstJump.Internal.Estimates.Budget
import FirstJump.Internal.Estimates.Cuts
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

def sheet (r m : N M) : Layout M :=
  ⟨_,_,_,_,fair r,fair m,fair m,fair 0,wordIndex (fair m) (fair m)⟩
def plane (r m : N M) (X : Real M) := (sheet r m).frame X

theorem planeGood (g : q.l ≤ r) (m : N M) : (sheet r m).Good q :=
  ⟨word_address _ _ rfl,g⟩

theorem planeLegal (g : q.l ≤ r) (m : N M) (X : Real M) :
    (plane r m X).Legal (action X) q := Layout.legal (planeGood g m) X

def pairAt (r m : N M) (X : Real M) (i u : N M) :=
  join (point (fair m) ((plane r m X).v (point (fair r) i))) (point (fair m) u)

def faceTrial (E : Real M) (β : Real M → Real M) (G : Real M → Fn M) (row : Fn M)
    (n d : N M) (q : Selector M) (x X : Real M) (r m i u a : N M) (z : Real M) :=
  (plane r m X).D (point (fair r) i) ∧ q.Hit (point (fair r) i) (point (fair m) u) ∧
  let t := vd (plan (L2.grid G row)) d x (join (point (fair r) i) (point (fair m) a))
  Fiber E (β t) (Chart.record (G t)) (row n) m (pairAt r m X i u) z

theorem face_cells (b : InModel β) (v : L2.Graph G) (e : Inside row)
    (l : q.l ≤ r) :
    Cells (faceTrial E β G row n d q x X r m) := by
  intro Γ A I J K Y i j k y
  let f := pointD (fair r) i
  let u := pointD (fair m) j
  let z := vdD (FnV.fixed (clock (L2.grid_def v e)).inside) (Num.const d)
    (RV.const x) (f.join (pointD (fair m) k))
  have h := (planeLegal l m X).decode
  exact (h.region f).and ((q.hitD f u).and
    (Majorants.Internal.trialD _ (b z) (chartD (v z)) (Num.const _) (Num.const _)
      (((pointD (fair m) (h.measured f)).join u).join y)))

theorem face_local (i u a : N M) :
    Local m (faceTrial E β G row n d q x X r m i u a) :=
  fun _ _ e g => ⟨g.1,g.2.1,fiberL _ _ _ _ _ _ _ _ e g.2.2⟩

theorem reduced (s : ∀ x, Majorants.Internal.Family E lev (β x) (G x))
    (row : Fn M) (z y : Real M) (n m : N M) :
    stretch (size (Fiber E (β z) (Chart.record (G z)) (row n) m y) m) m ≤
      plus (L2.grid G row n z (ev m) (Grid.digit (fair (ev m)) y)) 1 := by
  have p := fiber_bound s row z y n (leP m m)
  rw [stretch_assoc] at p
  have t := cancel_stretch p
  rw [show (1:N M) = S 0 from rfl,ps,p0]
  exact t

theorem zero_iff_miss {P : Real M → Prop} (h : ∀ x, ¬ P x) (m : N M) :
    size P m = 0 :=
  (Card.zero (P:=slice P m) (fun _ ⟨y,_,f⟩ => h y f)).value

end FirstJump.Internal.Estimates
