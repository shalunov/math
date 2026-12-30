import FirstJump.Internal.Estimates.UniformScalar

/-! A layout contains physical prefix widths and the address map into H.
Its decoder is canonical. Both the good cells and the decoded prefixes
are computed with only a finite prefix of the scalar parameter. -/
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
open RR.Internal.Rounding
open FirstJump.Coding.Internal
variable {H : N M → Real M → N M → Fn M}
open FirstJump.Scalar.Internal

structure Layout (M : Model.{u}) where
  R : N M
  B : N M
  U : N M
  J : N M
  cr : Coins R
  cm : Coins B
  cu : Coins U
  ct : Coins J
  addr : N M → N M → N M

namespace Layout
variable {t : Layout M} {X Y : Real M} {ℓ d n : N M} {q : Selector M}

def center (t : Layout M) (X : Real M) := point t.cr (Grid.digit t.cr X)
def frame (t : Layout M) (X : Real M) : Frame M :=
  ⟨t.R,t.B,t.U,t.J,t.cr,t.cm,t.cu,t.ct,steady t.cm.width t.cr.width (t.center X),
    decode t.cr t.cm (action (t.center X)),t.addr⟩

def Good (t : Layout M) (q : Selector M) :=
  Address t.B t.U (pow (plus t.cm.width t.cu.width)) t.addr ∧ q.l ≤ t.cr.width

theorem frame_equal (e : Agree X Y t.cr.width) : t.frame X = t.frame Y := by
  have z := (Grid.digit_iff t.cr (Grid.digit_get t.cr Y).1 X).mpr
    ((cyl_eq e).trans (Grid.digit_get t.cr Y).2.symm)
  unfold frame center
  rw [z]

theorem legal (h : t.Good q) (X : Real M) :
    (t.frame X).Legal (action X) q := by
  let Z := t.center X
  have v : InModel (action Z) := fun r => transformD M r (RV.const _)
  have w := decoder t.cr t.cm v
  refine ⟨⟨fun y => steadyD (Num.const _) (Num.const _) (RV.const Z) y,
    fun _ _ e g => steady_swap (fun _ _ => rfl) e g,w.measured,w.window,
    fun _ _ => (Grid.digit_get t.cm _).1,?_⟩,h.1,h.2⟩
  intro b
  refine empty_price (fun r p => p.2 ?_) b
  have z : Agree Z X t.cr.width := point_eq _ _
  have g : steady t.cm.width t.cr.width Z r := p.1
  change decode t.cr t.cm (action Z) r = Grid.digit t.cm (action X r)
  rw [decode_exact t.cr t.cm _ (show resolves (action Z) t.cm.width t.cr.width r from
    fun s e => g s Z e (fun _ _ => rfl))]
  exact (Grid.digit_iff _ (Grid.digit_get _ _).1 _).mpr
    ((cyl_eq (g r X (fun _ _ => rfl) z)).trans (Grid.digit_get _ _).2.symm)

theorem loss (ad : AD M) (h : triple (1 : N M) ≤ ℓ) (b m : N M) :
    ∃ n, ∀ t : Layout M, t.cm.width = m → n ≤ t.cr.width →
      ∀ X, Strip ℓ X → Thin (fun r => ¬(t.frame X).D r) b := by
  obtain ⟨n,u⟩ := steady_uniform ad h m b
  refine ⟨n,fun t e l X x => (u X x).sub (fun r p g => p ?_)⟩
  change steady t.cm.width t.cr.width (t.center X) r
  rw [e]
  exact steady_swap (fun j k => (point_eq t.cr X j k).symm)
    (fun _ _ => rfl) (steady_mono l g)

def readDepth (t : Layout M) (H : N M → Real M → N M → Fn M) (d : N M) :=
  plus t.cr.width (ev (pos (Coding.Internal.plan H) d))

def price (t : Layout M) (H : N M → Real M → N M → Fn M) (P : Real M → Prop)
    (q : Selector M) (L d n : N M) (x X : Real M) :=
  (t.frame X).score P q L 0 (first H d n (t.frame X).level x)

theorem price_local (h : Majorant H) (t : Layout M) (P : Real M → Prop)
    (q : Selector M) (L d n : N M) {x y X Y : Real M}
    (v : Agree x y (t.readDepth H d)) (w : Agree X Y (t.readDepth H d)) :
    t.price H P q L d n x X = t.price H P q L d n y Y := by
  unfold price
  rw [frame_equal (t:=t) (w.mono (leP _ _))]
  have g : first H d n (t.frame Y).level x = first H d n (t.frame Y).level y := by
    funext r s
    unfold first
    rw [stage_local (clock h.internal) (v.mono (leQ _ _))
      (R:=join r s) (T:=join r s) (fun _ _ => rfl)]
  rw [g]

end Layout
end FirstJump.Internal.Estimates
