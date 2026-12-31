import MartinLR.Stable
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100

open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A : N M} {c : Coins A}

/-- Unlike a freely chosen terminal table, the finite law uses the actual
schedule vertex and the dyadic lower approximation on the whole cell. -/
def frozen (Δ : Real M → Real M) (f : Fn M) (x m : Real M) (e n d k p : N M) :
    Process M := fun g t => if Ordering n g then
      L2.approx (tables Δ (vd f d x (pairPart t))) (cp (cp e n) g) k p (join m (seedPart t))
    else 0

def depth (f : Fn M) (d k : N M) := ev (plus (ev (pos f d)) k)

theorem frozenD (h : Data F v₀ E i u β Δ) (a : Clock f)
    (x m : Real M) (e n d k p : N M) :
    Energy.Scalar (frozen Δ f x m e n d k p) := by
  intro Γ C I X g r
  let z := vdD (FnV.fixed a.inside) (Num.const d) (RV.const x) (pairD r)
  apply Num.cond (Weighted.orderingD (Num.const n) g) _ (Num.const 0)
  exact (quoteD (h.graph z) ((Num.const (cp e n)).cp g) ((RV.const m).join (seedD r))
    (Num.const k) (Num.const p)).lo

theorem frozen_window (a : Clock f) (b : depth f d k ≤ w) (p g : N M) :
    Window w (frozen Δ f x m e n d k p g) := by
  intro r t v
  have u := pair_agree v b
  have j := seed_agree v b
  have z : vd f d x (pairPart r) = vd f d x (pairPart t) :=
    FirstJump.Coding.Internal.stage_local a (fun _ _ => rfl) (u.mono (leP _ _))
  unfold frozen
  rw [z]
  split
  · exact L2.approxW _ _ _ _ _ _ (join_window (fun _ _ => rfl) (j.mono (leQ _ _)))
  rfl

theorem terminal (h : Data F v₀ E i u β Δ) (a : Clock f) (b : depth f d k ≤ c.width)
    (x m : Real M) (e n p : N M) :
    Weighted.Terminal c (frozen Δ f x m e n d k p) n (orderLimit n) p := by
  have z : Energy.Scalar (frozen Δ f x m e n d k p) := frozenD h a _ _ _ _ _ _ _
  refine ⟨z,fun g _ => frozen_window a b p g,?_,?_⟩
  · intro r g _ b
    exact not_not.mp fun q => b (ite_eq_right q)
  intro r
  let y := vd f d x (pairPart r)
  have t := (h.rows.member y).canonical.1
  have a₀ : Inside (Weighted.atTape (frozen Δ f x m e n d k p) r) :=
    graph_exists (z (Num.norm (V.root M)) (RV.const r))
  apply ll _ (h.probability y (cp e n) (join m (seedPart r)) k p (orderLimit n))
  apply sigma_mono a₀ (floor_inside t.valid.inside (cp e n) (join m (seedPart r)) k p)
  intro g _
  unfold Weighted.atTape frozen
  split
  · exact refl _
  exact zle _

theorem stable_observed (b : ∀ t, Stable β Δ f x m P e n l t)
    (a : l ≤ d) (z : l ≤ k) (v₁ : l ≤ w) (p g : N M) (t : Real M) :
    stretch (outcome (Reading.leftIn P w) (leafOrder (W β Δ f x m e) w n) g t) p ≤
      plus (frozen Δ f x m e n d k p g t) 1 := by
  unfold Weighted.outcome Energy.ind
  split
  · rename_i u
    obtain ⟨c,t₀⟩ := u
    obtain ⟨G,A⟩ := (b t).resolve_left fun q => c (stage_mono v₁ t q)
    let r := sample (Cyl t w)
    have v₂ : Agree t r l := (agreeCyl (sample_mem _)).mono v₁
    have V := A r _ m _ v₂ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    have j : W β Δ f x m e n r = G := read_order (β:=β ∘ v f x) (Δ:=Δ ∘ v f x) V.1
    have t₁ : g = G := t₀.trans j
    have h := agree_limit f x (pairPart t) a
    have u := A t (vd f d x (pairPart t)) m (seedPart t) (fun _ _ => rfl)
      (fun i v => (h i v).symm) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [t₁,plus_one]
    unfold frozen
    rw [ite_eq_left u.1.letter.1]
    exact u.2 k p z
  rw [zero_stretch]
  exact zle _

end MartinLR.Signed
