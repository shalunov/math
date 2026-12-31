import MartinLR.Catalog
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
open Rounding (distance)

/-- A numerical comparison only. D and Q are fixed for the whole
catalog, but d and ρ+v are auxiliary, chosen after each finite horizon. -/
def Accurate (Δ : Real M → Real M) (f D Q : Fn M) (x m : Real M) (e : N M) :=
  ∀ n L, ∃ d ρ v₁, L ≤ d ∧ L ≤ plus ρ v₁ ∧ ev (eight (orderLimit n)) ≤ pow ρ ∧
    ∀ l r, n ≤ l → l ≤ L →
      let k := plus ρ v₁
      let p := rateAt f d k L
      let t := rateAt f (D (cp n l)) (Q (cp n l)) l
      t ≤ p ∧ ∀ g, g < orderLimit n →
        stretch (distance
          (projected (L2.list (sizeAt f d k L)) (frozen Δ f x m e n d k k) l r g)
          (stretch (entry Δ f x m e n (D (cp n l)) (Q (cp n l)) l r g) (IU823FO.cut p t))) ρ ≤ pow p

theorem comparison (u₀ : Data F v₀ E i u β Δ) (v : Clock f) (h : Library Δ f x)
    (a : Computes (bit x) D) (b : Computes (bit x) Q) (z : Accurate Δ f D Q x m e) :
    Comparison Δ f (catalog h a b e) m e := by
  intro n L
  obtain ⟨d,ρ,v₁,t,s,U,Y⟩ := z n L
  let k := plus ρ v₁
  refine ⟨d,k,ρ,v₁,_,L2.list (sizeAt f d k L),t,s,leP _ _,leQ _ _,U,?_⟩
  intro l r u v₁
  obtain ⟨p,H⟩ := Y l r u v₁
  refine ⟨?_,fun g j => ?_⟩
  · rw [catalog_precision]
    exact p
  rw [catalog_count] at j
  rw [catalog_align u₀ v h a b e l _ m r j]
  refine ⟨fun g₀ => entry_valid (x:=x) (m:=m) (r:=r) (e:=e) (d:=D (cp n l))
    (k:=Q (cp n l)) (l:=l) u₀ v j ?_,H g j⟩
  intro q
  rw [q,zero_stretch] at g₀
  exact g₀ rfl

end MartinLR.Tables
