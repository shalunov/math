import MartinLR.Tower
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
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}

theorem change_cube (h : Measured G) (a : Window c.width G) (w : c.width ≤ b₀.width)
    (z : l ≤ c.width) (x : Real M) :
    times B (Energy.cond c G l x) = times A (Energy.cond b₀ G l x) := by
  have v := tower (c:=c) (b₀:=b₀) h (fun _ _ u => a _ _ (u.mono w)) z x
  rw [full_cond b₀ a] at v
  rw [←v]
  unfold Energy.cond scale
  exact (times_mass c B (H:=fun y => G (patch l x y))
    (fun y => h (patchD (Num.const _) (RV.const _) y))).symm

theorem local_outcome (P : Real M) (H : Process M) (n w g : N M) :
    Window w (outcome (Reading.leftIn P w) (leafOrder H w n) g) := by
  intro x y a
  have h : Reading.leftIn P w x ↔ Reading.leftIn P w y :=
    ⟨Reading.leftL _ _ _ _ a,Reading.leftL _ _ _ _ (fun i v => (a i v).symm)⟩
  simp only [Weighted.outcome,Energy.ind,Weighted.labeled,leafOrder,cyl_eq a,h]
  congr 1 <;> exact Subsingleton.elim _ _

theorem coarse_hist (h : Data F v₀ E i u β Δ) (a : Clock f)
    (b : Weighted.Piece P x y J₀ j q (W β Δ f x m e))
    (s₀ : ∀ t, Stable β Δ f x m P e n w t)
    (v₁ : w ≤ c.width) (v₂ : w ≤ d) (v₃ : w ≤ k)
    (z : c.width ≤ b₀.width) (D : depth f d k ≤ b₀.width)
    (v₀' : l ≤ c.width) (u₀ : g < orderLimit n) (p : N M) (r : Real M) :
    scaledHist c (Reading.leftIn P c.width) (leafOrder (W β Δ f x m e) c.width n) l r
      (plus p b₀.width) g ≤ plus (projected c (coarsen b₀ (frozen Δ f x m e n d k p)
        c.width) l r g) (times A B) := by
  let G := leafOrder (W β Δ f x m e) c.width n
  have f₀ : Measured G := fun w => b.code (Num.const n) (sampleD (cylD w (Num.const _)))
  have f₁ : Energy.Scalar (outcome (Reading.leftIn P c.width) G) :=
    Weighted.outcomeD (Reading.leftR _ _) f₀
  have U : Measured (Weighted.outcome (Reading.leftIn P c.width) G g) := Energy.Scalar.row f₁ g
  have T := terminal (c:=b₀) h a D x m e n p
  have t := hist_bound (G:=Weighted.outcome (Reading.leftIn P c.width) G g)
    (H:=frozen Δ f x m e n d k p g) b₀ p l r U (Energy.Scalar.row T.code g)
    (stable_observed s₀ v₂ v₃ v₁ p g)
  have v := left_mono A t
  rw [times_add,Weighted.right_shift,←change_cube U (local_outcome _ _ _ _ _) z v₀' r] at v
  rw [coarse_project T u₀ v₀']
  unfold scaledHist Weighted.histogram
  rw [←Weighted.denom b₀,Weighted.right_shift]
  exact v

end MartinLR.Signed
