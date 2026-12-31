import MartinLR.TimeSynthesis
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Space
open MartinLR.Time
open Classical Computes
open MartinLR.Hyp (Full)
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2 (list)
open FirstJump.Internal.Shifted (tables AE)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution MartinLR.Rates
open MartinLR.Recovery.Hidden
open FirstJump.Coding.Internal
open Rounding
open RR.Internal.Listing.Lottery.Grid (digit digit_get digitD draw_design)
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M}
variable {a b c d e i j n q g w k l p h L B d' k' : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K I₁ I₂ I₃ I₄ I₅ : Γ → N M}
variable {f u₀ t₀ : Fn M} {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
variable {G V : Real M → N M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5800
variable {a' b' : N M}

open MartinLR.Signed (pad schedule orderGrid pad_def)
open MartinLR.Tables (sizeAt rateAt)
open MartinLR.Tables (entry)
variable {o : N M} {G₀ : Real M → N M}
open Signed (frozen order_def order_majorant)
open Weighted (Ordering)
open FirstJump.Internal.Shifted (fubini_out fubini_in)
open RR.Internal.Consumer RR.Internal.Chart

variable {a₁ a₂ b₁ b₂ t₁ t₂ f₁ f₂ : N M}
open MartinLR.Steady (FixedStage SpatialStatement)

def stageTable (Δ : Real M → Real M) (f : Fn M) (d : N M) (x t : Real M) :=
  tables Δ (vd f d x (pairPart t))
def seed (m t : Real M) := join m (seedPart t)

def bands (Δ : Real M → Real M) (f : Fn M) (e d p : N M) (m : Real M)
    (j : N M) (t : Real M) :=
  ∀ x, L2.Band (stageTable Δ f d x t) e p j (seed m t)

theorem bandsD (h : Data F v₀ E i u β Δ) (a : Clock f) (e d p : N M) (m : Real M) :
    ChoiceDef M (bands Δ f e d p m) := by
  intro Γ A I Y j t
  apply allR
  exact bandD (h.graph (vdD (FnV.fixed a.inside) (Num.const _) (RV.view (V.last _))
    (pairD t.up))) (Num.const _) (Num.const _) j.up ((RV.const m).join (seedD t.up))

theorem bands_mono (Δ : Real M → Real M) (f : Fn M) (e d p : N M) (m : Real M) :
    nested (bands Δ f e d p m) :=
  fun b _ v x _ t => v x _ (ll b t)

theorem all_tapes (ad : AD M) (h : Data F v₀ E i u β Δ) (a : Clock f) :
    AE (fun m => AE (fun t => ∀ j, Converges (tables Δ (Recovery.Hidden.vertex f j)) (seed m t))) := by
  let R := fun y => ∀ j, Converges (tables Δ (Recovery.Hidden.vertex f j)) y
  have v : ChoiceDef M (fun j y => Converges (tables Δ (Recovery.Hidden.vertex f j)) y) :=
    fun j y => convergesD (h.graph (vertexD a.inside j)) y
  have u : Region M R := by
    intro Γ A X y
    apply D.allN
    exact v (Num.norm (V.last A)) y.up
  have r : AE R := by
    apply ae_all ad v
    intro j
    have b := (h.rows.member (Recovery.Hidden.vertex f j)).canonical.1
    exact converges_ae ad b.valid b.coherent b.cube
  apply (fubini_out false ad u r).mono
  intro m s
  apply fubini_in (P:=fun t => R (seed m t)) false ad
    (fun t => u ((RV.const m).join (seedD t)))
  change AE (fun b => AE (fun v => R (seed m (join b v))))
  simp only [seed,seed_join]
  exact (FirstJump.Internal.Shifted.random_ae m).mono fun _ _ => s

theorem bands_exist (h : Data F v₀ E i u β Δ) (a : Clock f)
    (b : ∀ j, Converges (tables Δ (Recovery.Hidden.vertex f j)) (seed m t))
    (e d p : N M) : ∃ j, bands Δ f e d p m j t := by
  let w := ev (pos f d)
  let Q := fun i j => L2.Band (stageTable Δ f d (atm w i) t) e p j (seed m t)
  have z : ∀ i, i < pow w → ∃ j, Q i j := by
    intro i _
    obtain ⟨v,g⟩ := vertex_at a d (atm w i) (pairPart t)
    have r := b v e p
    rw [g] at r
    exact r
  obtain ⟨j,s⟩ := Rates.finite_bound (P:=Q) (fun i j =>
    bandD (h.graph (vdD (FnV.fixed a.inside) (Num.const _) (pointD (list w) i)
      (RV.const _))) (Num.const _) (Num.const _) j (RV.const _))
    (fun _ _ _ b v _ y => v _ (ll b y)) (pow w) z
  refine ⟨j,fun x => ?_⟩
  have r := s _ (digit_get (list w) x).1
  unfold Q stageTable atm at r
  rw [stage_local (d:=d) a (point_eq (list w) x) (fun _ _ => rfl)] at r
  exact r

theorem uniform_cut (ad : AD M) (h : Data F v₀ E i u β Δ) (a : Clock f)
    (s : AE (fun t => ∀ j, Converges (tables Δ (Recovery.Hidden.vertex f j)) (seed m t)))
    (e d p k : N M) : ∃ j, Thin (fun t => ¬bands Δ f e d p m j t) k :=
  ae_exhaust ad (bandsD h a e d p m) (bands_mono Δ f e d p m)
    (s.mono fun _ v => bands_exist h a v e d p) k

end MartinLR.Space
