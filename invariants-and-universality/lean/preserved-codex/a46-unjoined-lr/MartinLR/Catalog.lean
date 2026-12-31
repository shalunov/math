import MartinLR.BookRead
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
open FirstJump.Minima.Internal (accessSelf)

def band (i : N M) := cp (lo i) (lo (hi i))
theorem band_key (n l : N M) (r : Real M) : band (keyAt n l r) = cp n l := by
  rw [band,keyAt,lo_cp,hi_cp,lo_cp]

theorem band_pc (x : Real M) : Computes (bit x) band := ident.left.pair ident.right.left

structure Library (Δ : Real M → Real M) (f : Fn M) (x : Real M) : Prop where
  schedule : Computes (bit x) f
  rows : Computes (bit x) (book Δ f)

theorem library_cone (h : Data F v₀ E i u β Δ) (a : Clock f) :
    OnCone (Library Δ f) :=
  ⟨join (code f) (code (book Δ f)), fun _ b =>
    ⟨codeRead a.inside ((join_l _ _).trans b),codeRead (book_in h a) ((join_r _ _).trans b)⟩⟩

def exponent (f D Q : Fn M) (i : N M) :=
  rateAt f (D (band i)) (Q (band i)) (lo (hi i))
def lookup (Δ : Real M → Real M) (f D Q : Fn M) (x : Real M) (e i : N M) :=
  book Δ f (address f x e (D (band (lo i))) (Q (band (lo i))) (lo i) (hi i))

theorem exponent_pc (h : Library Δ f x) (a : Computes (bit x) D) (b : Computes (bit x) Q) :
    Computes (bit x) (exponent f D Q) := by
  have d := a.ap (band_pc x)
  have q := b.ap (band_pc x)
  have t := h.schedule.left.ap d
  have j := (t.add t).add q
  exact q.add (ident.right.left.add (j.add j))

theorem lookup_pc (h : Library Δ f x) (a : Computes (bit x) D) (b : Computes (bit x) Q) (e : N M) :
    Computes (bit x) (lookup Δ f D Q x e) := by
  have d := (a.ap (band_pc x)).ap ident.left
  have q := (b.ap (band_pc x)).ap ident.left
  have p := h.schedule.left.ap d
  have w := (accessSelf x).cylinder (p.add p)
  exact h.rows.ap ((((kon e).pair (d.pair q)).pair ident.left).pair (w.pair ident.right))

def catalog (h : Library Δ f x) (a : Computes (bit x) D) (b : Computes (bit x) Q)
    (e : N M) : Catalog x :=
  orderCatalog x (exponent f D Q) (fun i => Q (band i)) (lookup Δ f D Q x e)
    (exponent_pc h a b) (b.ap (band_pc x)) (lookup_pc h a b e)

theorem catalog_count (h : Library Δ f x) (a : Computes (bit x) D) (b : Computes (bit x) Q)
    (e : N M) : (catalog h a b e).count = orderLimit := rfl

theorem catalog_precision (h : Library Δ f x) (a : Computes (bit x) D) (b : Computes (bit x) Q)
    (e n l : N M) (r : Real M) :
    (catalog h a b e).precision (keyAt n l r) = rateAt f (D (cp n l)) (Q (cp n l)) l := by
  change exponent _ _ _ _ = _
  rw [exponent,band_key,keyAt,hi_cp,lo_cp]

theorem catalog_exact (v : Clock f) (h : Library Δ f x) (a : Computes (bit x) D)
    (b : Computes (bit x) Q) (e n l : N M) (m r : Real M) :
    dataRow (catalog h a b e) m (keyAt n l r) =
      IU823FO.tab (orderLimit n) (entry Δ f x m e n (D (cp n l)) (Q (cp n l)) l r) := by
  change lookup Δ f D Q x e (cp (keyAt n l r) (Cyl m (Q (band (keyAt n l r))))) = _
  rw [lookup,lo_cp,hi_cp,band_key,book_exact v]

theorem catalog_align (u₀ : Data F v₀ E i u β Δ) (v : Clock f)
    (h : Library Δ f x) (a : Computes (bit x) D) (b : Computes (bit x) Q)
    (e l p : N M) (m r : Real M) (g₀ : g < orderLimit n) :
    aligned (catalog h a b e) m n p l r g =
      stretch (entry Δ f x m e n (D (cp n l)) (Q (cp n l)) l r g)
        (IU823FO.cut p (rateAt f (D (cp n l)) (Q (cp n l)) l)) := by
  unfold aligned Weighted.alignAt
  dsimp only
  rw [catalog_count,catalog_precision,catalog_exact v,Weighted.rebase_read _ _ g₀,
    look_tab (entry_inside u₀ v _ _ _ _ _ _ _ _) g₀]

end MartinLR.Tables
