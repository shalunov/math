import MartinLR.Distribution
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


/-- Approximation at a terminal representative of the whole sample tape.
Values outside the ordering alphabet are set to zero. -/
def vertex (Δ : Real M → Real M) (x m : Real M) (e n l p w : N M) :
    Weighted.Process M :=
  fun g r => if Weighted.Ordering n g then
    let y := sample (Cyl r w)
    L2.approx (tables Δ (join x (pairPart y))) (cp (cp e n) g) l p (join m (seedPart y))
    else 0

theorem Data.vertex_scalar (h : Data F v₀ E i u β Δ) (x m : Real M) (e n l p w : N M) :
    Energy.Scalar (vertex Δ x m e n l p w) := by
  intro Γ A I X g r
  let y := sampleD (cylD r (Num.const w))
  let t := h.graph ((RV.const x).join (pairD y))
  apply Num.cond (Weighted.orderingD (Num.const n) g) _ (Num.const 0)
  exact (quoteD t ((Num.const (cp e n)).cp g) ((RV.const m).join (seedD y))
    (Num.const l) (Num.const p)).lo

theorem Data.terminal (h : Data F v₀ E i u β Δ) (x m : Real M) (e n l p : N M)
    {a : N M} (c : Coins a) :
    Weighted.Terminal c (vertex Δ x m e n l p c.width) n (orderLimit n) p := by
  have z : Energy.Scalar (vertex Δ x m e n l p c.width) := h.vertex_scalar _ _ _ _ _ _ _
  refine ⟨z,?_,?_,?_⟩
  · intro g _ r s b
    unfold vertex; rw [cyl_eq b]
  · intro r g _ b
    exact not_not.mp fun q => b (ite_eq_right q)
  intro r
  let y := IU8114.sample (Cyl r c.width)
  let t := (h.rows.member (join x (pairPart y))).canonical
  have a₀ : Inside (Weighted.atTape (vertex Δ x m e n l p c.width) r) :=
    graph_exists (z (Num.norm (V.root M)) (RV.const r))
  apply ll _ (h.probability (join x (pairPart y)) (cp e n) (join m (seedPart y)) l p (orderLimit n))
  apply sigma_mono a₀ (floor_inside t.1.valid.inside (cp e n) (join m (seedPart y)) l p)
  intro g _
  unfold Weighted.atTape vertex
  split
  · exact refl _
  exact zle _

theorem denotation_ne (v : Weighted.Ordering n g) : g ≠ 0 := by
  intro t; subst g
  have c : cp (0 : N M) 0 = 0 := by
    rw [cp,p0,p0,tri]
    exact iter_zero _ (fun a b => b.add a.s)
  have h₀ : hi (0 : N M) = 0 := (congrArg hi c.symm).trans (hi_cp _ _)
  have a₀ : pred (0 : N M) = 0 := iter_zero _ (fun a _ => a)
  have e (i : N M) : look 0 i = 0 := by
    rw [IU823FO.look,h₀,lo_zero,a₀,zcut,pop,iter_zero _ (fun _ b => b.hi),lo_zero]
  have u := (v.1 (Cyl (blank M) n) ⟨_,rfl⟩).1
  rw [e] at u
  exact lt0 _ (Sle.mp u)

theorem emitted {j : N M}
    (p : Weighted.Ordering n (orderProcess β Δ m j n r)) :
    Emits (β (pairPart r)) (Δ (pairPart r)) m j n (orderProcess β Δ m j n r) (seedPart r) := by
  have q := (pick_iff 0 (fun g =>
    Emits (β (pairPart r)) (Δ (pairPart r)) m j n g (seedPart r))
    (orderProcess β Δ m j n r)).mp rfl
  exact (q.resolve_right (fun h => denotation_ne p h.1)).1

end MartinLR.Distribution
