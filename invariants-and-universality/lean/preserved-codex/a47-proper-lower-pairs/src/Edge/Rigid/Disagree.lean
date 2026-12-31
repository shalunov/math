import Edge.Rigid.Separate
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

def unequal (m : N M) (H : N M → Fn M) (x y : N M) : N M :=
  if SamePrefix m (H x) (H y) then 0 else 1

def codeAt (q m : N M) (H : N M → Fn M) (r x : N M) := projection q r (H x) m

def masks (q m : N M) (H : N M → Fn M) (r x y : N M) :=
  miss (codeAt q m H r x) (codeAt q m H r y)

def Fits (n m q : N M) (H : N M → Fn M) := ∀ x, x < n → ∀ i, i < m → H x i < q

theorem rowV (a : Matrix H) (x : Num A p) : FnV A (fun z => H (p z)) :=
  a x.up (Num.norm (V.last A))

theorem unequal_in (a : Matrix H) (m : N M) : Matrix (unequal m H) := by
  intro Γ A X Y x y
  let k := Num.norm (V.last A)
  have h : D A (fun z => SamePrefix m (H (X z)) (H (Y z))) :=
    D.allN ((k.lt (Num.const m)).imp ((a x.up k).eq (a y.up k)))
  exact Num.cond h (Num.const _) (Num.const _)

theorem code_matrix (a : Matrix H) (q m : N M) : Matrix (codeAt q m H) :=
  fun r x => projectD q r (rowV a x) (Num.const m)

theorem masksD (a : Matrix H) (q m : N M) (r : Num A I₁) (x : Num A I₂) (y : Num A I₃) :
    Num A (fun z => masks q m H (I₁ z) (I₂ z) (I₃ z)) :=
  missD (code_matrix a q m r x) (code_matrix a q m r y)

theorem collision_mask (a : Matrix H) (p : 0 < q) (u : Fits n m q H)
    (l : x < n) (t : y < n) :
    pow m * unequal m H x y ≤ 2*sigma (pow m) (fun r => masks q m H r x y) := by
  unfold unequal
  split
  · rw [←mul_eq,times_comm,times0];exact zle _
  next h =>
    have r : ∃ j, j < m ∧ H x j ≠ H y j :=
      Classical.byContradiction fun g => h (fun j l => Classical.byContradiction fun z => g ⟨j,l,z⟩)
    obtain ⟨j,w,e⟩ := r
    rw [←mul_eq,times_one]
    exact separation (a.row x) (a.row y) p (u _ l) (u _ t) w e

theorem masks_sum (a : Matrix H) (n m q : N M) :
    totalMat n n (fun x y => sigma (pow m) (fun r => masks q m H r x y)) =
    sigma (pow m) fun r => disagreement n (codeAt q m H r) := by
  let W := masks q m H
  have t (x) : Matrix (fun y r => W r x y) := fun y r => masksD a q m r (Num.const _) y
  have d : Matrix (fun x r => sigma n (fun y => W r x y)) := by
    intro Γ A X R x r
    exact sigmaD (A:=A) (Num.const _) (F:=fun i y => W (R i) (X i) y)
      (masksD a q m r.up x.up (Num.norm (V.last _)))
  have g : Matrix (fun x y => sigma (pow m) (fun r => W r x y)) := by
    intro Γ A X Y x y
    exact sigmaD (A:=A) (Num.const _) (F:=fun i r => W r (X i) (Y i))
      (masksD a q m (Num.norm (V.last _)) x.up y.up)
  have r : Matrix (fun r x => sigma n (fun y => W r x y)) := fun i j => d j i
  have y : Inside (fun r => disagreement n (codeAt q m H r)) := by
    have e : Matrix (fun r x => sigma n (fun y => W r y x)) := by
      intro Γ A R X p l
      exact sigmaD (A:=A) (Num.const _) (F:=fun i y => W (R i) y (X i))
        (masksD a q m p.up (Num.norm (V.last _)) l.up)
    exact e.total n
  apply Eq.trans _ (sigma_eq (r.total n) y ?_)
  · refine Eq.trans ?_ (interchange d n (pow m))
    exact sigma_eq (g.total n) (d.total _) (fun x _ => interchange (f:=fun y r => W r x y) (t x) _ _)
  intro j _
  have z : Matrix (W j) := fun x y => masksD a q m (Num.const j) x y
  exact interchange z n n

end Edge.Rigid
