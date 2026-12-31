import Edge.Rigid.Bias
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

def pick (r j : N M) := pow j ≤ Letter.offset (pow (S j)) r

def partStep (q r : N M) (f : Fn M) (j z : N M) := if pick r j then cyc q z (f j) else z

def projection (q r : N M) (f : Fn M) (n : N M) := iter 0 (partStep q r f) n

theorem powNum (p : Num A I₁) : Num A (fun z => pow (I₁ z)) := stretchD (Num.const _) p

theorem pickD (r : Num A I₁) (j : Num A I₂) :
    D A (fun z => pick (I₁ z) (I₂ z)) := by
  have a : Inside (fun i => Letter.offset (lo i) (hi i)) :=
    (splitPC (o:=Null M) ident.left ident.right).right.1
  have t := (FnV.fixed a).call ((powNum j.s).cp r)
  simp only [lo_cp,hi_cp] at t
  exact (powNum j).le t

theorem stage (a : Inside f) (q r : N M) : Step (partStep q r f) :=
  fun x y => Num.cond (pickD (Num.const _) x) (cycD _ y ((FnV.fixed a).call x)) y

theorem projectD {L : Γ → Fn M} (q : N M) (r : Num A I₁) (a : FnV A L) (n : Num A I₂) :
    Num A (fun z => projection q (I₁ z) (L z) (I₂ z)) :=
  let x := (Num.norm (V.last A)).up
  let y := Num.norm (V.last A.up)
  Num.iter (s:=fun z => partStep q (I₁ z) (L z)) (Num.const _) n
    (Num.cond (pickD r.up.up x) (cycD _ y (a.up.up.call x)) y)

theorem project_zero (a : Inside f) (q r : N M) : projection q r f 0 = 0 :=
  iter_zero _ (stage a q r)

theorem project_step (a : Inside f) (q r n : N M) :
    projection q r f (S n) = if pick r n then cyc q (projection q r f n) (f n)
      else projection q r f n := iter_succ _ (stage a q r) _

theorem project_range (a : Inside f) (p : 0 < q) (l : ∀ j, j < n → f j < q) (r : N M) :
    projection q r f n < q := by
  apply D.ind (r:=fun j => j ≤ n → projection q r f j < q) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp ((projectD q (Num.const _) (FnV.fixed a) j).lt (Num.const _))
  · intro _;rw [project_zero a];exact p
  intro j ih t
  rw [project_step a]
  have z := ih (.inr (Sle.mp t))
  split
  · exact (cyc_spec z (l _ (Sle.mp t))).1
  exact z

theorem pick_period (l : j < n) (r : N M) : pick (plus (pow n) r) j ↔ pick r j := by
  obtain ⟨i,e⟩ := apart (Sle.mpr l)
  have g : pow n = times (pow i) (pow (S j)) := by rw [e,pow,stretch_assoc,←power_right,times_comm];rfl
  unfold pick
  rw [g,off_shift (pow_pos _)]

theorem project_period (a : Inside f) (q r n : N M) :
    projection q (plus (pow n) r) f n = projection q r f n := by
  apply D.ind (r:=fun i => i ≤ n → projection q (plus (pow n) r) f i = projection q r f i) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp ((projectD q (Num.const _) (FnV.fixed a) j).eq
      (projectD q (Num.const _) (FnV.fixed a) j))
  · intro _;rw [project_zero a,project_zero a]
  intro j ih t
  rw [project_step a,project_step a q r,ih (.inr (Sle.mp t))]
  simp only [pick_period (Sle.mp t)]

end Edge.Rigid
