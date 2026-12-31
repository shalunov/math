import MartinLR.LawCompact
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Distribution
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Refines present)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}} {b B m r s t v x y E : Real M} {d e g i j n q w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
variable {f a : Fn M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open RR.Internal.Cubical RR.Internal.Rounding
open FirstJump.Internal.Shifted (BiRegion bracketTable cutAt cutAt_spec brackets_recovered)

open FirstJump.Internal.Shifted (tables bracketTableD)

open Hyp
variable {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}


open FirstJump.Internal.Shifted (join_window)

variable {P : Real M} {J₀ : Weighted.Catalog x}

open Weighted (Process Ordering outcome leafOrder labeled projected scaledHist)


def reports (β Δ : Real M → Real M) (x m : Real M) (e : N M) :=
  orderProcess (β ∘ join x) (Δ ∘ join x) m e

theorem Data.hit (h : Data F v₀ E i u β Δ)
    (a : Filled E β Δ x m e n l r) (b : l ≤ k) (p : N M) :
    let g := reports β Δ x m e n r
    Weighted.Ordering n g ∧
      pow p ≤ S (L2.approx (tables Δ (join x (pairPart r))) (cp (cp e n) g)
        k p (join m (seedPart r))) := by
  let y := join x (pairPart r)
  let s := join m (seedPart r)
  obtain ⟨g,t⟩ := a
  have z := (h.rows.member y).canonical.1
  have c : Emits (β y) (Δ y) m e n g (seedPart r) := by
    have a := (FirstJump.Majorants.Internal.event_iff E (β y) (Δ y) (cp (cp e n) g) s
      (blank M)).mpr ⟨l,t _⟩
    rw [←h.record y] at a
    have j := (h.events.event z.valid).mp a
    simpa only [lo_cp,hi_cp,(h.rows.member y).canonical.2.2] using j
  have eq : reports β Δ x m e n r = g :=
    read_order (β:=β ∘ join x) (Δ:=Δ ∘ join x) c
  dsimp only
  rw [eq]
  refine ⟨c.letter.1,?_⟩
  have v : Fiber E (β y) (Δ y) (cp (cp e n) g) l s = Reading.universeSet :=
    funext fun t₀ => propext ⟨fun _ => trivial,fun _ => t t₀⟩
  have A := fiber_mass E (β y) (Δ y) (cp (cp e n) g) s b
  rw [v,whole,pow,stretch_swap] at A
  have D := z.dominates (cp (cp e n) g) s k (ev k) (refl _) p
  rw [(h.rows.member y).canonical.2.2] at D
  apply ll _ (z.valid.narrow _ _)
  apply cancel_stretch (n:=ev k)
  rw [pow,stretch_swap]
  exact ll (stretch_mono _ (cancel_stretch A)) D

theorem Data.observed (h : Data F v₀ E i u β Δ)
    (a : ∀ r, Nearby E β Δ x m P e n l r) (b : l ≤ k) (v : l ≤ w)
    (p g : N M) (r : Real M) :
    stretch (outcome (Reading.leftIn P w) (leafOrder (reports β Δ x m e) w n) g r) p ≤
      plus (vertex Δ x m e n k p w g r) 1 := by
  unfold Weighted.outcome Energy.ind
  split
  · rename_i y
    obtain ⟨c,t⟩ := y
    have u := (a r).resolve_left fun q => c (stage_mono v r q)
    obtain ⟨j,z⟩ := h.hit (u _ ((agreeCyl (sample_mem (Cyl r w))).mono v)) b p
    rw [plus_one,t]
    unfold vertex leafOrder
    rw [ite_eq_left j]
    exact z
  rw [zero_stretch]; exact zle _

theorem hist_bound {a : N M} (c : Coins a) {G H : Real M → N M} (p j : N M)
    (r : Real M) (g : Measured G) (h : Measured H)
    (v : ∀ y, stretch (G y) p ≤ plus (H y) 1) :
    stretch (Energy.cond c G j r) p ≤ plus (Energy.cond c H j r) a := by
  let Y := fun y => patch j r y
  have z : Measured (fun y => G (Y y)) := fun u => g (patchD (Num.const _) (RV.const _) u)
  have d : Measured (fun y => H (Y y)) := fun u => h (patchD (Num.const _) (RV.const _) u)
  let G₀ := fun i => G (Y (Energy.point c i))
  let H₀ := fun i => H (Y (Energy.point c i))
  have t : Inside G₀ := measured_in c (F:=fun y => G (Y y)) z
  have w : Inside H₀ := measured_in c (F:=fun y => H (Y y)) d
  have b : Inside (fun i => stretch (G₀ i) p) :=
    graph_exists (t:=fun i => stretch (G₀ i) p)
      (stretchD ((FnV.fixed t).call (Num.norm (V.root M))) (Num.const p))
  change stretch (sigma a G₀) p ≤ plus (sigma a H₀) a
  have m : sigma a (fun _ => (1:N M)) = a := times_one a
  rw [←Weighted.sigma_scale p t]
  have j₀ : sigma a (fun i => plus (H₀ i) 1) = plus (sigma a H₀) a :=
    (sigma_add w (inside_const 1) a).trans (congrArg (plus (sigma a H₀)) m)
  rw [←j₀]
  exact sigma_mono b (inside_add w (inside_const 1)) (fun i _ => v (Y (Energy.point c i)))

end MartinLR.Distribution
