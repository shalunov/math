import Directed.EnergyTest
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {r u v y₀ L : N M}
variable {p₁ p₂ p₃ p₄ : Γ → N M}

/-- The estimate is relative to the actual population of this one
observation cell. All depths are internal, including the induction
length in the backwards tree computation. -/
theorem overshoot_price (h : Inside f) (a : m ≤ span f j) (i e l v : N M) :
    stretch (size (overshoot f j i m e l v) (span f j)) l ≤
      stretch (mass f j i v) e := by
  let D := overshoot f j i m e l v
  have d : Region M D := fun x => overshootD h _ _ _ _ _ (Num.const _) x
  have w (n : N M) : ∀ r X, plus r n = m → AtDepth D f j i v e l X r := by
    apply IU823FO.D.ind (r:=fun n => ∀ r X, plus r n = m → AtDepth D f j i v e l X r) _ _ _ n
    · apply IU823FO.D.allN
      apply allR
      let n := (Num.norm (V.root M)).up.up
      let r := (Num.norm (V.last (base M))).up
      let x := RV.view (V.last (base M).up)
      exact ((r.add n).eq (Num.const _)).imp (depthD h d j i v e l x r)
    · intro r X t
      rw [p0] at t
      subst r
      exact depth_end h _ _ _ _ _ _ _
    intro n ih r X t
    rw [ps,← sp] at t
    have y := ll (leP _ _) (ll (.inl t) a)
    exact depth_fork h d (overshootL h a i e l v) (fun _ u => u.1) y (fun Z _ => ih _ Z t)
  have u := w m 0 (blank M) (zp _)
  unfold AtDepth overlap at u
  rw [root,root,expense_zero h,expense_zero h] at u
  exact weight_root (size_mono d (cellR h j i v) _ (fun _ z => z.1)) u

theorem overshoot_bound (h : Inside f) (a : m ≤ span f j) (i e l : N M) (n : N M) :
    Thin (gather (overshoot f j i m e (plus l e)) n) l := by
  have d : ChoiceDef M (overshoot f j i m e (plus l e)) := overshootD h j i m e (plus l e)
  have q : ChoiceDef M (cell f j i) := fun v x => cellD h (Num.const _) (Num.const _) v x
  have z : Disjoint (cell f j i) := fun _ _ _ b c => Eq.trans (Eq.symm b) c
  have s := gather_bound d q (overshootL h a i e (plus l e)) (cellL f j i)
    (fun _ _ _ b c => z _ _ _ b.1 c.1) z (overshoot_price h a i e (plus l e)) n
  apply clopen_thin (n:=span f j) (fun x => gatherD d (Num.const _) x)
    (gather_local (overshootL h a i e (plus l e)) _)
  rw [stretch_assoc] at s
  exact ll (cancel_stretch s) (size_le (fun x => gatherD q (Num.const _) x) _)

end Predictor

end Directed
