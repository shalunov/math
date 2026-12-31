import MartinLR.Recovery.SoftDef
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (Measured Window point_eq point_id pointD)
open FirstJump.Coding.Internal (fair)
variable {φ : Real M → N M} {δ : N M}

open Consumer Chart
open FirstJump.Majorants.Internal (Converges quoteD limitD)
open FirstJump.Majorants.Internal.L2 (Band band_side approx approxW Graph grid)
variable {T : Real M → Fn M} {row : Fn M}

variable {Q₁ : Γ → N M}

theorem soft_start (ad : AD M) (a : GridTables T row) (v : Kept U i h) (d : N M)
    (u : ∀ x r, Smooth (T (vd (strong (grid T row)) d x r)) (Kept U i))
    (b : ∀ x r, FiniteSum (grid T row) (vd (strong (grid T row)) d x r) h) (p j : N M) :
    Later fun n => ∃ l, ∀ s, Kept U i s → Agree h s l →
      Thin (HighStart (grid T row) d s n p) j := by
  let s := strong (grid T row)
  let L := wordCap (ev (pos s d))
  let y := stateParent s d
  let f := fun k => plus j (S k)
  let P := fun k => Low (grid T row) (y k) h (softBudget p (f k))
  let c := strong_clock a.terms
  have t : Binary P := fun k n =>
    lowD a.terms (stateD (FnV.fixed c.inside) (Num.const _) k) (RV.const _)
      ((Num.const (S p)).add ((Num.const _).add k.s).s.s) n
  apply (finite_later t L (fun k _ => vanishing a.terms (b (stateX k) (stateR k)) _)).map
  intro n q
  let R := fun k => Soft (grid T row) (y k) h U i n p (f k)
  have g : Binary R := fun k l => softD a.terms
    (stateD (FnV.fixed c.inside) (Num.const _) k) h U i n p ((Num.const j).add k.s) l
  have r : ∀ k, k < L → Later (R k) := fun k e =>
    soft_price ad a v (u (stateX k) (stateR k)) (q k e)
  obtain ⟨l,w⟩ := finite_later g L r
  refine ⟨l,fun z m e => ?_⟩
  let F := fun k x => k < L ∧ Later fun l => startCut (grid T row) (y k) z n p l x
  have t₀ : ChoiceDef M F := fun k x => (k.lt (Num.const _)).and
    (start_laterD a.terms (stateD (FnV.fixed c.inside) (Num.const _) k) z
      (Num.const n) (Num.const p) x)
  have v₀ (k) : Thin (F k) (plus j (S k)) := by
    by_cases g₀ : k < L
    · exact (w l (refl _) k g₀ z m e).sub fun _ t => t.2
    exact empty_price (fun _ t => g₀ t.1) _
  apply (thin_sum ad t₀ v₀).sub
  rintro x ⟨X,R,Y⟩
  refine ⟨stateWord s d X R,(state_rep c d X R).1,?_⟩
  unfold y s
  rwa [(state_rep c d X R).2.1]

end MartinLR.Recovery.Hidden
