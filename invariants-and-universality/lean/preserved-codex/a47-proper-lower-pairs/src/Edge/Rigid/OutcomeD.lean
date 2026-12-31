import Edge.Rigid.Refine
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

def array (M : Model.{u}) (W : M.obj) (i j : N M) := val M W (cp i j)

theorem arrayD (w : IU823FO.V A W) (x : Num A p) (y : Num A p') :
    Num A (fun z => array M (W z) (p z) (p' z)) := (FnV.rd w).call (x.cp y)

theorem array_exists (a : Matrix F) : ∃ W : M.obj, array M W = F := by
  let j := Num.norm (V.root M)
  have i : Inside (fun x => F (lo x) (hi x)) := graph_exists (a j.lo j.hi)
  obtain ⟨W,h⟩ := i
  exact ⟨W,by funext i j;simp only [array,h.fun_eq,lo_cp,hi_cp]⟩

theorem fun_exists (a : Inside f) : ∃ W : M.obj, val M W = f :=
  let ⟨W,h⟩ := a
  ⟨W,h.fun_eq⟩

theorem array_inside (W : M.obj) : Matrix (array M W) :=
  fun x y => arrayD (V.const _) x y

theorem val_inside (W : M.obj) : Inside (val M W) :=
  graph_exists ((FnV.rd (V.const _)).call (Num.norm (V.root M)))

theorem atD (w : IU823FO.V A W) (x : Num A p) :
    FnV A (fun z => array M (W z) (p z)) :=
  arrayD w.up x.up (Num.norm (IU823FO.V.last A))

theorem meanV (w : IU823FO.V A W) (n : Num A p) :
    FnV A (fun z => meanSum (p z) (array M (W z))) := by
  unfold FnV meanSum
  let j := Num.norm (IU823FO.V.last A)
  exact sigmaD (A:=A.up) n.up
    (F:=fun z i => array M (W z.1) i (asN M z.2))
    (arrayD w.up.up (Num.norm (IU823FO.V.last _)) j.up)

theorem massD {L : Γ → Fn M} (a : FnV A L) (q : N M) :
    Num A (fun z => mass2 q (L z)) := by
  unfold mass2
  exact sigmaD (A:=A) (Num.const _) (F:=fun z i => L z i * L z i) (timesD a a)

theorem rawD (a : IU823FO.V A W) (n : Num A p) (q : N M) :
    Num A (fun z => raw (p z) q (array M (W z))) := by
  unfold raw
  exact sigmaD (A:=A) n (F:=fun z i => mass2 q (array M (W z) i))
    (massD (atD a.up (Num.norm (IU823FO.V.last _))) q)

theorem offsetV {L L' : Γ → Fn M} (a : FnV A L) (b : FnV A L') (q : N M) (y : Num A p) :
    Num A (fun z => offsetGap q (p z) (L z) (L' z)) :=
  gapD (A:=A) (F₀:=L) (G₀:=fun z => rotateAt q (p z) (L' z)) a
    (b.up.call (cycD q y.up (Num.norm (IU823FO.V.last _)))) q

theorem topD {X : Γ → M.obj} (a : IU823FO.V A U) (b : IU823FO.V A V) (z : IU823FO.V A X)
    (n : Num A p) (q : N M) :
    Num A (fun i => top (p i) q (array M (U i)) (array M (V i)) (val M (X i))) := by
  let y := Num.norm (IU823FO.V.last A)
  unfold top
  exact sigmaD (A:=A) n
    (F:=fun z i => offsetGap q (val M (X z) i)
      (meanSum (p z) (array M (U z))) (meanSum (p z) (array M (V z))))
    (offsetV (meanV a.up n.up) (meanV b.up n.up) q ((FnV.rd z.up).call y))

theorem bottomD {X : Γ → M.obj} (a : IU823FO.V A U) (b : IU823FO.V A V) (c : IU823FO.V A W)
    (t : IU823FO.V A X) (n : Num A p) (q : N M) :
    Num A (fun z => bottom (p z) q (array M (U z)) (array M (V z)) (array M (W z)) (val M (X z))) := by
  let x := Num.norm (IU823FO.V.last A)
  let y := Num.norm (IU823FO.V.last A.up)
  let r := fun z => fee q (array M (U z)) (array M (V z)) (array M (W z)) (val M (X z))
  unfold bottom totalMat
  exact sigmaD (A:=A) n (F:=fun z i => sigma (p z) (r z i))
    (sigmaD (A:=A.up) n.up (F:=fun z => r z.1 (asN M z.2))
      (offsetV (atD a.up.up y) (atD b.up.up (arrayD c.up.up x.up y)) q
        ((FnV.rd t.up.up).call x.up)))

theorem outcomeD {X : Γ → M.obj} (a : IU823FO.V A U) (b : IU823FO.V A V) (c : IU823FO.V A W)
    (t : IU823FO.V A X) (n : Num A p) (q : N M) :
    D A (fun z => Outcome (p z) q (array M (U z)) (array M (V z)) (array M (W z)) (val M (X z))) :=
  ((timesD n (timesD n (rawD b n q))).add (timesD (Num.const _) (topD a b t n q))).le
    ((timesD (Num.const _) (timesD n (bottomD a b c t n q))).add (timesD n (massD (meanV b n) q)))

end Edge.Rigid
