import Directed.Tick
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
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {E H₀ : N M → Real M → Prop} {v L r : N M}
variable {n₁ n₂ n₃ n₄ : Γ → N M}

def share (E : N M → Real M → Prop) (i : N M) (x : Real M) (m L b : N M) :=
  amt (fun y => bit y m = b ∧ E i y) x m L

def gapAt (E H₀ : N M → Real M → Prop) (i L ω : N M) (x : Real M) (m : N M) :=
  tick (share E i x m L 0) (share E i x m L 1)
    (share H₀ i x m L 0) (share H₀ i x m L 1) ω

def variation (E H₀ : N M → Real M → Prop) (i L ω : N M) (x : Real M) (m : N M) :=
  iter (ev ω) (fun r w => plus w (gapAt E H₀ i L ω x r)) m

theorem shareD (g : ChoiceDef M E) (u : Num A p) (a : RV A x)
    (m : Num A q) (l : Num A n₁) (b : N M) :
    Num A (fun w => share E (p w) (x w) (q w) (n₁ w) b) := by
  apply measureD (P:=fun w => onBlock
    (fun y => bit y (q w) = b ∧ E (p w) y) (x w) (q w)) l
  let z := RV.view (V.last A.up)
  exact (agreeD a.up.up z m.up.up).and
    (((bitD z m.up.up).eq (Num.const b)).and (g u.up.up z))

theorem gapAtD (g : ChoiceDef M E) (h : ChoiceDef M H₀) (u : Num A p)
    (l : Num A n₁) (b : Num A n₂) (a : RV A x) (m : Num A q) :
    Num A (fun w => gapAt E H₀ (p w) (n₁ w) (n₂ w) (x w) (q w)) :=
  tickD (shareD g u a m l 0) (shareD g u a m l 1)
    (shareD h u a m l 0) (shareD h u a m l 1) b

theorem variationD (g : ChoiceDef M E) (h : ChoiceDef M H₀) (u : Num A p)
    (l : Num A n₁) (b : Num A n₂) (a : RV A x) (m : Num A q) :
    Num A (fun w => variation E H₀ (p w) (n₁ w) (n₂ w) (x w) (q w)) :=
  Num.iter (s:=fun w r v => plus v (gapAt E H₀ (p w) (n₁ w) (n₂ w) (x w) r))
    (b.add b) m ((Num.norm (V.last A.up)).add
      (gapAtD g h u.up.up l.up.up b.up.up a.up.up (Num.norm (V.last A)).up))

theorem variation_step (g : ChoiceDef M E) (h : ChoiceDef M H₀) (i L ω : N M)
    (X : Real M) : Step (fun r w => plus w (gapAt E H₀ i L ω X r)) :=
  fun m v => v.add (gapAtD g h (Num.const _) (Num.const _) (Num.const _) (RV.const _) m)

theorem variation_zero (g : ChoiceDef M E) (h : ChoiceDef M H₀) (i L ω : N M) (X : Real M) :
    variation E H₀ i L ω X 0 = ev ω := iter_zero _ (variation_step g h _ _ _ _)

theorem variation_s (g : ChoiceDef M E) (h : ChoiceDef M H₀) (i L ω : N M)
    (X : Real M) (m : N M) :
    variation E H₀ i L ω X (S m) = plus (variation E H₀ i L ω X m) (gapAt E H₀ i L ω X m) :=
  iter_succ _ (variation_step g h _ _ _ _) m

end Predictor

end Directed
