import MartinLR.SpaceMean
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

theorem paired (a : Measured G) (b : Measured V) (w : Window i G) (v : Window j V)
    (s : ∀ x, G x ≤ pow k') (t : ∀ x, V x ≤ pow k)
    (e : Thin (fun x => ¬Cross (G x) k' (V x) k (S (plus p l))) (S (plus p l))) (r : Real M) :
    Cross (Energy.cond (list i) G l r) (plus k' i)
      (Energy.cond (list j) V l r) (plus k j) p := by
  have W : Window (plus i j) G := fun _ _ z => w _ _ (z.mono (leP ..))
  have U : Window (plus i j) V := fun _ _ z => v _ _ (z.mono (leQ ..))
  have y := conditional_cross a b W U s t e r
  rw [Time.extend_cond a w (leP i j),Time.extend_cond b v (leQ i j),Exit.cut_plus] at y
  have c : IU823FO.cut (plus i j) j = i := by rw [comm,Exit.cut_plus]
  rw [c,←stretch_assoc _ j k,←stretch_assoc _ i k',comm j k,comm i k'] at y
  rw [Cross,show plus (plus k' i) (plus k j) = plus (plus k' k) (plus i j) from add_swap ..]
  exact y

theorem cap (h : Data F v₀ E i u β Δ) (x m : Real M) (e n d k g : N M) (t : Real M) :
    frozen Δ f x m e n d k k g t ≤ pow k := by
  unfold frozen
  by_cases z : Ordering n g
  · rw [ite_eq_left z]
    exact L2.approx_cap (h.rows.member (vd f d x (pairPart t))).canonical.1.cube _ _ _ _
  rw [ite_eq_right z]
  exact zle _

theorem fixed (ad : AD M) (h : Data F v₀ E i u β Δ) (a : Clock f)
    (e n l g d p : N M) : AE (FixedStage Δ f e n l g d p) := by
  apply (all_tapes ad h a).mono
  intro m z
  let b := S (plus p l)
  let v₁ := S (S (S b))
  obtain ⟨j,c⟩ := uniform_cut ad h a z (Time.line e n g) d v₁ b
  refine ⟨plus j v₁,fun k v k' w x r => ?_⟩
  let G := frozen Δ f x m e n d k' k' g
  let V := frozen Δ f x m e n d k k g
  have y : Thin (fun t => ¬Cross (G t) k' (V t) k b) b := by
    apply c.sub
    intro t u₁ h₀
    apply u₁
    unfold G V frozen
    by_cases v₀ : Ordering n g
    · rw [ite_eq_left v₀,ite_eq_left v₀]
      let t₀ := (h.rows.member (vd f d x (pairPart t))).canonical.1
      exact band_cross t₀.valid t₀.cube (h₀ x) w v
    rw [ite_eq_right v₀,ite_eq_right v₀,Cross,zero_stretch,zero_stretch,distance,
      (IU823FO.cut_le ..).mpr (refl _),p0,zero_stretch]
    exact zle _
  have m₁ : Measured G := Energy.Scalar.row (Signed.frozenD h a x m e n d k' k') g
  have m₂ : Measured V := Energy.Scalar.row (Signed.frozenD h a x m e n d k k) g
  have w₁ : Window (sizeAt f d k' l) G := Signed.frozen_window a (leQ ..) k' g
  have w₂ : Window (sizeAt f d k l) V := Signed.frozen_window a (leQ ..) k g
  exact paired m₁ m₂ w₁ w₂ (cap h x m e n d k' g) (cap h x m e n d k g) y r

theorem spatial (M : Model.{u}) : SpatialStatement M := by
  intro K₀ E v₀ F β Δ u i f ad h a e n l g d p
  exact fixed ad h a e n l g d p

end MartinLR.Space
