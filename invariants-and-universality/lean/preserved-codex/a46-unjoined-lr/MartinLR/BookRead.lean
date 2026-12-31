import MartinLR.Book
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Tables
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp MartinLR.Signed
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open Weighted (aligned keyAt Catalog dataRow)
open FirstJump.Coding.Internal (wordsD stage_local)
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M} {D Q : Fn M}

theorem entry_local (a : Clock f) {x' m' r' : Real M}
    (X : Agree x x' (ev (pos f d))) (Y : Agree m m' k) (R : Agree r r' l)
    (e n : N M) : entry Δ f x m e n d k l r = entry Δ f x' m' e n d k l r' := by
  have v : frozen Δ f x m e n d k k = frozen Δ f x' m' e n d k k := by
    funext g t
    have h : vd f d x (pairPart t) = vd f d x' (pairPart t) :=
      stage_local a X (fun _ _ => rfl)
    unfold frozen
    rw [h]
    split
    · exact L2.approxW _ _ _ _ _ _ (join_window Y (fun _ _ => rfl))
    rfl
  funext g
  unfold entry
  rw [v]
  exact cw _ _ _ _ _ R

def address (f : Fn M) (x : Real M) (e d k i j : N M) :=
  cp (cp (cp e (cp d k)) i) (cp (Cyl x (ev (pos f d))) j)

theorem book_exact (a : Clock f)
    (e n d k l : N M) (x m r : Real M) :
    book Δ f (address f x e d k (keyAt n l r) (Cyl m k)) =
      IU823FO.tab (orderLimit n) (entry Δ f x m e n d k l r) := by
  have v := entry_local (Δ:=Δ) (x:=x) (m:=m) (r:=r) (d:=d) (k:=k) (l:=l) a
    (agreeCyl (sample_mem _)) (agreeCyl (sample_mem _)) (agreeCyl (sample_mem _)) e n
  simp only [book,address,keyAt,lo_cp,hi_cp]
  rw [v]

theorem entry_inside (h : Data F v₀ E i u β Δ) (a : Clock f) (e n d k l : N M)
    (x m r : Real M) : Inside (entry Δ f x m e n d k l r) :=
  graph_exists (entryD h a (RV.const x) (RV.const m) (Num.const e) (Num.const n) (Num.const d)
    (Num.const k) (Num.const l) (RV.const r) (Num.norm (V.root M)))

theorem entry_valid (h : Data F v₀ E i u β Δ) (a : Clock f)
    (b : g < orderLimit n) (v : entry Δ f x m e n d k l r g ≠ 0) : Ordering n g := by
  have z : depth f d k ≤ (L2.list (sizeAt f d k l)).width := leQ _ _
  exact (terminal h a z x m e n k).localOrder l r g b v

theorem entry_total (h : Data F v₀ E i u β Δ) (a : Clock f)
    (x m : Real M) (e n d k l : N M) (r : Real M) :
    sigma (orderLimit n) (entry Δ f x m e n d k l r) ≤ pow (rateAt f d k l) := by
  have z : depth f d k ≤ (L2.list (sizeAt f d k l)).width := leQ _ _
  exact (terminal h a z x m e n k).localCap l r

end MartinLR.Tables
