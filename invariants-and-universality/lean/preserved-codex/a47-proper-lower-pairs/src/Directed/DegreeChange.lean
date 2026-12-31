import Directed.PiecewiseChange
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
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}
variable {τ : N M → Real M → N M} {p₀ : N M → Real M → N M → N M}

def bilateral (F G : Real M → Real M) (i : N M) (x : Real M) :=
  (Program.readout (F x) (lo i)).v = (G x).v ∧
  (Program.readout (G x) (hi i)).v = (F x).v

theorem bilateralD (a : MapD F) (b : MapD G₀) : ChoiceDef M (bilateral F G₀) :=
  fun i x => ((Program.readoutD (a x) i.lo).v.eq (b x).v).and
    ((Program.readoutD (b x) i.hi).v.eq (a x).v)

theorem bilateral_match (v : bilateral F G₀ i X) (w : bilateral F G₀ i Y) :
    F X = F Y ↔ G₀ X = G₀ Y := by
  constructor
  · intro t
    exact (Real.ext v.1).symm.trans (Eq.trans (congrArg (fun z => Program.readout z (lo i)) t)
      (Real.ext w.1))
  intro t
  exact (Real.ext v.2).symm.trans (Eq.trans (congrArg (fun z => Program.readout z (hi i)) t)
    (Real.ext w.2))

theorem bilateral_exists (p : degree (F X) = degree (G₀ X)) : ∃ i, bilateral F G₀ i X := by
  obtain ⟨v,w⟩ := (degree_eq _ _).mp p
  obtain ⟨i,t⟩ := Finite.compile w
  obtain ⟨j,u⟩ := Finite.compile v
  refine ⟨cp i j,?_⟩
  rw [bilateral,lo_cp,hi_cp,Program.readout_exact t,Program.readout_exact u]
  exact ⟨rfl,rfl⟩

/-- Real observations may be related by different programs on
different inputs. At almost every point of degree equality the
sum of rounded squared changes up to each horizon m, at scale 2^m,
is eventually bounded by one common multiple of that scale. -/
theorem degree_change (ad : AD M) (a : MapD F) (b : MapD G₀)
    (h : RowsAt F universeSet f R) (g : RowsAt G₀ universeSet g₀ U₀)
    (r : ∀ j, j ≤ f j) (w : ∀ j, j ≤ g₀ j) :
    AE (fun x => degree (F x) = degree (G₀ x) →
      LimitedBill (pathTrack h x) (pathTrack g x)) :=
  (piecewise_change ad a b h g r w (bilateralD a b) (fun _ _ _ => bilateral_match)).mono
    fun _ t v => t (bilateral_exists v)

theorem signal_degree (F : Real M → Real M) (τ : N M → Real M → N M)
    (i : N M) (x : Real M) :
    degree (signal F τ i x) = degree (column (F x) i) := by
  apply (degree_eq _ _).mpr
  refine ⟨join_le ?_ (TLe.refl _),join_r _ _⟩
  exact read_tape ((Check.eq ident (kon _)).congr (fun _ => (token_bit _ _).symm))

end Predictor

end Directed
