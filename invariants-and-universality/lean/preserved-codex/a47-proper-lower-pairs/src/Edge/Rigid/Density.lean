import Edge.Rigid.PairPrice
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

open Directed

theorem pay_cut {U : Real M} (ad : AD M) (z : ¬Cut true U (S k) X m) :
    Thin (onBlock (OpenAt U 0) X m) (plus k m) := by
  let C := fun j => onBlock (IU821FO.stage U 0 (plus m j)) X m
  have c : ChoiceDef M C := fun j y =>
    (agreeD (RV.const _) y (Num.const _)).and (stageD (RV.const _) (Num.const _) ((Num.const m).add j) y)
  have v : nested C := fun t _ h => ⟨h.1,stage_mono (monoR _ t) _ h.2⟩
  have b (j) : Thin (C j) (S (plus k m)) := by
    apply clopen_thin (blockR (stageR _ _ _) _ _) (blockL (stageL _ _ _) _ (leP _ _))
    rw [←sp,stretch_assoc,←Predictor.block_full X (leP m j)]
    exact stretch_mono _ (portion z (leP _ _))
  apply (nested_price ad c v b).sub
  intro Y h
  obtain ⟨j,p⟩ := (covered ..).mp h.2
  exact ⟨j,h.1,stage_mono (leQ _ _) _ p⟩

theorem even_dense {D₀ : Real M → Prop} (ad : AD M) (p : Region M D₀)
    (h : ¬AE (fun X => ¬D₀ X)) (k : N M) :
    ∃ X m, Thin (onBlock (fun x => ¬D₀ x) X (ev m)) (plus k (ev m)) := by
  apply Classical.byContradiction
  intro t
  apply h
  intro b
  apply Thin.sub (from_closed (b:=b) ad p _)
  · exact fun _ x => not_not.mp x
  intro U v
  apply closed_gap (b:=S (S k))
  intro X n
  apply Classical.byContradiction
  intro f
  have r := pay_cut ad f
  rw [sp] at r
  obtain ⟨m,e|e⟩ := parity n
  · subst n
    refine t ⟨X,m,(r.either r).sub ?_⟩
    exact fun Y g => .inl ⟨g.1,not_not.mp fun a => g.2 (v Y a)⟩
  subst n
  have l : ev (S m) = S (S (ev m)) := evS m
  refine t ⟨X,S m,?_⟩
  rw [l,ps]
  exact r.sub (fun Y g => ⟨g.1.mono (.inr (next _)),not_not.mp fun a => g.2 (v Y a)⟩)

theorem both_nd (ad : AD M) :
    AE (fun X : Real M => NonDyadic (fstTape X) ∧ NonDyadic (sndTape X)) := by
  apply fubini_in false ad (fun x => (ndR (fstD x)).and (ndR (sndD x)))
  apply (random_ae (blank M)).mono
  intro R a
  apply (random_ae (blank M)).mono
  intro Z b
  simp only [FirstJump.Internal.Shifted.part,FirstJump.Internal.Shifted.weave,
    Bool.false_eq_true,ite_false,fst_join,snd_join]
  exact ⟨random_nondyadic a,random_nondyadic b⟩

end Edge.Rigid
