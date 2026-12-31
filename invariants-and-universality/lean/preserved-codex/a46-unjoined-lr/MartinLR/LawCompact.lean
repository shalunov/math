import MartinLR.Filled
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


def Nearby (E : Real M) (β Δ : Real M → Real M) (x m P : Real M)
    (e n l : N M) (r : Real M) :=
  stage P 0 l r ∨ ∀ y, Agree r y l → Filled E β Δ x m e n l y

theorem Data.nearD (h : Data F v₀ E i u β Δ) (x m P : Real M) (e : N M)
    (n : Num C I) (l : Num C J) (r : RV C X) :
    D C (fun z => Nearby E β Δ x m P e (I z) (J z) (X z)) := by
  apply D.or (stageD (RV.const _) (Num.const _) l r)
  apply allR
  let y := RV.view (V.last C)
  exact (agreeD r.up y l.up).imp (h.filledD x m e n.up l.up y)

theorem Nearby.mono (a : Nearby E β Δ x m P e n l r) (v : l ≤ k) :
    Nearby E β Δ x m P e n k r :=
  a.imp (stage_mono v _) (fun q y b => (q y (b.mono v)).mono v)

theorem Data.ready (h : Data F v₀ E i u β Δ)
    (b : Weighted.Piece P x y J₀ j q (orderProcess (β ∘ join x) (Δ ∘ join x) m e)) (n : N M) :
    ∃ l, ∀ r, Nearby E β Δ x m P e n l r := by
  apply bounded_stage (P:=Nearby E β Δ x m P e n)
    (fun l r => h.nearD x m P e (Num.const n) l r) _ (fun _ _ v _ a => a.mono v)
  · intro r
    by_cases p : OpenAt P 0 r
    · obtain ⟨l,w⟩ := (covered ..).mp p
      exact ⟨l,.inl w⟩
    obtain ⟨_,_,_,_,z⟩ := b.point r p
    obtain ⟨l,a⟩ := h.fills (z n).2
    obtain ⟨k,c⟩ := h.filled_open a
    exact ⟨plus k l,.inr fun s v => (c s (v.mono (leP _ _))).mono (leQ _ _)⟩
  intro l r s v a
  exact a.imp (stageL _ _ _ _ _ v) fun p y z => p y (fun i q => (v i q).trans (z i q))

theorem Data.uniform_horizon (h : Data F v₀ E i u β Δ)
    (b : Weighted.Piece P x y J₀ j q (orderProcess (β ∘ join x) (Δ ∘ join x) m e)) (t : N M) :
    ∃ l, ∀ n, n < t → ∀ r, Nearby E β Δ x m P e n l r := by
  apply D.ind (r:=fun t => ∃ l, ∀ n, n < t → ∀ r, Nearby E β Δ x m P e n l r) _ _ _ t
  · apply D.exN; apply D.allN
    let l := (Num.norm (V.last (base M))).up
    let n := Num.norm (V.last (base M).up)
    apply D.imp (n.lt (Num.norm (V.root M)).up.up)
    exact allR (h.nearD x m P e n.up l.up (RV.view (V.last _)))
  · exact ⟨0,fun n v => (lt0 n v).elim⟩
  rintro a ⟨l,p⟩
  obtain ⟨k,g⟩ := h.ready b a
  refine ⟨plus l k,fun n v r => ?_⟩
  rcases ltS.mp v with z|z
  · rw [z]; exact (g r).mono (leQ _ _)
  exact (p n z r).mono (leP _ _)

end MartinLR.Distribution
