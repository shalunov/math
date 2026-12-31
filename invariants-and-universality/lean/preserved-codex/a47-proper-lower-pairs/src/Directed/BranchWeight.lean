import Directed.Weight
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

def AtDepth (D : Real M → Prop) (f : Fn M) (j i v e l : N M) (X : Real M) (m : N M) :=
  Weight (amt D X m (span f j)) (overlap f j i v X m) (mass f j i v)
    (expense true f j i v X m) (expense false f j i v X m) m e l

theorem depthD (h : Inside f) (d : Region M D) (j i v e l : N M)
    (a : RV A x) (b : Num A p) : IU823FO.D A (fun w => AtDepth D f j i v e l (x w) (p w)) := by
  let c := Num.const (A:=A) j
  let t := Num.const (A:=A) i
  let s := Num.const (A:=A) v
  let z := timesD (stretchD (Num.const (mass f j i v)) (Num.const l))
    (expenseD h true c t s a b)
  let y := stretchD (stretchD (expenseD h false c t s a b) (Num.const e)) b
  exact (timesD (amtD d a b (Num.const _)) z).le
    (timesD (sqrD (overlapD h c t s a b)) y)

theorem depth_mono (h : Inside f) (d : Region M D) (s : ∀ x, D x → cell f j i v x)
    (X : Real M) (m : N M) :
    amt D X m (span f j) ≤ overlap f j i v X m :=
  size_mono (blockR d _ _) (blockR (cellR h _ _ _) _ _) _ (fun x u => ⟨u.1,s x u.2⟩)

theorem depth_fork (h : Inside f) (d : Region M D) (r : Local (span f j) D)
    (s : ∀ x, D x → cell f j i v x) (c : S m ≤ span f j)
    (t : ∀ y, Agree X y m → AtDepth D f j i v e l y (S m)) :
    AtDepth D f j i v e l X m := by
  rcases total (overlap f j i v X m) 0 with w|w
  · have a := ll (depth_mono h d s X m) w
    unfold AtDepth
    rw [a.resolve_right (lt0 _)]
    exact weight_zero _ _ _ _ _ _ _
  obtain ⟨Y,a,b⟩ := Exit.bit_split X m 0 (.inl rfl)
  obtain ⟨Z,u,o⟩ := Exit.bit_split X m 1 (.inr rfl)
  have q : overlap f j i v X m = plus (overlap f j i v Y (S m)) (overlap f j i v Z (S m)) :=
    Reading.split c a u b o (cellR h _ _ _) (cellL _ _ _ _)
  have g := t Y a
  have z := t Z u
  unfold AtDepth at *
  rw [Reading.split c a u b o d r,q]
  rw [q] at w
  rw [expense_push h _ _ _ _ a,expense_push h _ _ _ _ a] at g
  rw [expense_push h _ _ _ _ u,expense_push h _ _ _ _ u] at z
  have f₁ : factor true f j i v X m =
      ev (plus (sqr (overlap f j i v Y (S m))) (sqr (overlap f j i v Z (S m)))) := by
    unfold factor
    rw [side_branch _ _ _ _ a b,side_branch _ _ _ _ u o]
    rfl
  have f₂ : factor false f j i v X m =
      sqr (plus (overlap f j i v Y (S m)) (overlap f j i v Z (S m))) := congrArg sqr q
  rw [f₁,f₂] at g z
  exact weight_fork w g z

end Predictor

end Directed
