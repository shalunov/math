import MartinLR.Terminal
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


/-- At level l every auxiliary seed verifies the same letter. -/
def Filled (E : Real M) (β Δ : Real M → Real M) (x m : Real M) (e n l : N M) (r : Real M) :=
  ∃ g, ∀ t, Fiber E (β (join x (pairPart r))) (Δ (join x (pairPart r))) (cp (cp e n) g)
    l (join m (seedPart r)) t

theorem Data.filledD (h : Data F v₀ E i u β Δ) (x m : Real M) (e : N M)
    (n : Num C I) (l : Num C J) (r : RV C X) :
    D C (fun z => Filled E β Δ x m e (I z) (J z) (X z)) := by
  apply D.exN; apply allR
  have b : RV C (fun z => β (join x (pairPart (X z)))) :=
    h.rows.bases.graph ((RV.const x).join (pairD r))
  have d : RV C (fun z => Δ (join x (pairPart (X z)))) :=
    h.rows.charts.graph ((RV.const x).join (pairD r))
  let g := (Num.norm (V.last C)).up
  let t := RV.view (V.last C.up)
  exact FirstJump.Majorants.Internal.trialD E b.up.up d.up.up
    (((Num.const e).cp n.up.up).cp g) l.up.up (((RV.const m).join (seedD r.up.up)).join t)

theorem Filled.mono (a : Filled E β Δ x m e n l r) (q : l ≤ k) : Filled E β Δ x m e n k r := by
  obtain ⟨g,p⟩ := a
  exact ⟨g,fun t => trial_mono q (fun _ _ => id) _ (p t)⟩

theorem Data.filled_open (h : Data F v₀ E i u β Δ) (a : Filled E β Δ x m e n l r) :
    ∃ k, ∀ s, Agree r s k → Filled E β Δ x m e n l s := by
  obtain ⟨g,p⟩ := a
  obtain ⟨j,t⟩ := FirstJump.Majorants.Internal.persistent (E:=E) (b:=β (join x (pairPart r)))
    (h:=cp (cp e n) g) l
  obtain ⟨k,q⟩ := h.rows.valid.2 (join x (pairPart r)) j
  refine ⟨ev (plus k l),fun s v => ⟨g,fun w => ?_⟩⟩
  obtain ⟨b,z⟩ := q (join x (pairPart s)) (join_window (fun _ _ => rfl)
    ((pair_agree v (refl _)).mono (leP _ _)))
  have d := (seed_agree v (refl _)).mono (leQ _ _)
  have y : Agree (join (join m (seedPart r)) w) (join (join m (seedPart s)) w) l :=
    join_window (join_window (fun _ _ => rfl) d) (fun _ _ => rfl)
  obtain ⟨u,f,o,c⟩ := trialL _ _ _ _ _ _ _ y (p w)
  exact ⟨u,f,t b z u f.1 o,c⟩

theorem Data.fills (h : Data F v₀ E i u β Δ)
    (p : Weighted.Ordering n (orderProcess (β ∘ join x) (Δ ∘ join x) m e n r)) :
    ∃ l, Filled E β Δ x m e n l r := by
  let g := orderProcess (β ∘ join x) (Δ ∘ join x) m e n r
  let y := join x (pairPart r)
  let H := fun l => Fiber E (β y) (Δ y) (cp (cp e n) g) l (join m (seedPart r))
  have q : Emits (β y) (Chart.record (tables Δ y)) m (lo (cp e n)) (hi (cp e n)) g (seedPart r) := by
    rw [h.record,lo_cp,hi_cp]; exact emitted p
  have v (s) : ∃ l, H l s := by
    apply (FirstJump.Majorants.Internal.event_iff ..).mp
    have t := (h.events.event (t:=s) (h.rows.member y).canonical.1.valid).mpr q
    rw [(h.rows.member y).canonical.2.2] at t
    exact t
  have d : ChoiceDef M H := fun l s =>
    FirstJump.Majorants.Internal.trialD _ (RV.const _) (RV.const _) (Num.const _) l ((RV.const _).join s)
  obtain ⟨l,t⟩ := bounded_stage d (fun _ => fiberL _ _ _ _ _ _)
    (fun _ _ j _ => trial_mono j (fun _ _ => id) _) v
  exact ⟨l,g,t⟩

end MartinLR.Distribution
