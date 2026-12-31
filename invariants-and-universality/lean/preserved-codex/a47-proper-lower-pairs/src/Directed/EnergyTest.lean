import Directed.BranchWeight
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

def boundedCost (f : Fn M) (j i v : N M) (X : Real M) (m e : N M) :=
  expense true f j i v X m ≤ stretch (expense false f j i v X m) e

def overshoot (f : Fn M) (j i m e l v : N M) (X : Real M) :=
  cell f j i v X ∧ boundedCost f j i v X m e ∧ ¬limited f j i v X m l

theorem boundedCostD (h : Inside f) (d : Num A p) (u : Num A q) (v : Num A p₁)
    (a : RV A x) (m : Num A p₂) (b : Num A p₃) :
    IU823FO.D A (fun w => boundedCost f (p w) (q w) (p₁ w) (x w) (p₂ w) (p₃ w)) :=
  (expenseD h true d u v a m).le (stretchD (expenseD h false d u v a m) b)

theorem overshootD (h : Inside f) (j i m e l : N M) :
    ChoiceDef M (overshoot f j i m e l) :=
  fun v x => (cellD h (Num.const j) (Num.const i) v x).and
    ((boundedCostD h (Num.const _) (Num.const _) v x (Num.const _) (Num.const _)).and
      (limitedD h (Num.const _) (Num.const _) v x (Num.const _) (Num.const _)).neg)

theorem cost_move (h : Inside f) (j i v e : N M) (a : Agree X Y m) :
    boundedCost f j i v X m e ↔ boundedCost f j i v Y m e := by
  unfold boundedCost
  rw [expense_move h _ _ _ _ a,expense_move h _ _ _ _ a]

theorem limited_move (f : Fn M) (j i v l : N M) (a : Agree X Y m) :
    limited f j i v X m l ↔ limited f j i v Y m l := by
  unfold limited
  rw [overlap_move _ _ _ _ a]

theorem overshootL (h : Inside f) (a : m ≤ span f j) (i e l v : N M) :
    Local (span f j) (overshoot f j i m e l v) := by
  rintro x y u ⟨c,p,s⟩
  exact ⟨cellL _ _ _ _ _ _ u c,(cost_move h _ _ _ _ (u.mono a)).mp p,
    fun t => s ((limited_move _ _ _ _ _ (u.mono a)).mpr t)⟩

theorem depth_end (h : Inside f) (j i v m e l : N M) (X : Real M) :
    AtDepth (overshoot f j i m e l v) f j i v e l X m := by
  by_cases a : ∃ y, Agree X y m ∧ overshoot f j i m e l v y
  · obtain ⟨y,u,_,b,c⟩ := a
    apply weight_end (depth_mono h (D:=overshoot f j i m e l v)
      (fun x => overshootD h _ _ _ _ _ (Num.const _) x) (fun _ z => z.1) X m)
      ((cost_move h _ _ _ _ u).mpr b)
    exact le_of_lt ((total _ _).resolve_left fun z => c ((limited_move _ _ _ _ _ u).mp z))
  unfold AtDepth
  rw [Reading.zero (P:=overshoot f j i m e l v) (fun y t s => a ⟨y,t,s⟩)]
  exact weight_zero _ _ _ _ _ _ _

end Predictor

end Directed
