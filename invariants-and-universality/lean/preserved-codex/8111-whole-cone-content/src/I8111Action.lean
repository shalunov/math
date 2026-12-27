import I8111Selector

/-! Joint definability in the arena strategy and target node, including the branch selected at that node's ask prefix. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def localRule (T : Tree M) (P : M.obj) (k : N M) (L s Q w f h : M.obj) :=
  chooseAt T P k s Q w f (region T P Q) (selector T P Q L) L h

def action (T : Tree M) (P : M.obj) (k : N M) (L s h : M.obj) :=
  if depth T h ≤ ask k then raw M s (read M (inverseGraph T k) h)
  else
    let b := cut h (ask k)
    let z := read M (inverseGraph T k) b
    let v := read M s z
    localRule T P k L s (secondObj M v) (snoc z (ask k) v)
      (snoc b (ask k) (firstObj M v)) h

theorem variableWord (T : Tree M) (k : N M) (y : V C j) (p : V C u) (r : V C v) (a : V C d) :
    V C (fun i => Positive.word T k (j i) (u i) (v i) (d i)) := by
  have med : V C (fun i => Positive.medium T k (j i) (u i) (v i)) :=
    snocD y (Num.const (reply k)) ((p.rd (V.const (reply k).v)).ord r)
  apply drawD (F:=fun i => Positive.row T k (j i) (u i) (v i) (d i)) (depthD T a).v
  let x := V.last C
  exact V.ite (x.mem (V.const (finish k).v)) (med.up.rd x)
    ((a.up.rd x).ord (resD T r.up (cutD a.up (Num.norm x).s)))

theorem varClear (T : Tree M) (k : N M) (b : V C v) (h : V C u) :
    D C (fun i => Positive.Clear T k (v i) (u i)) := by
  apply D.allN
  let i := Num.norm (V.last C)
  exact ((Num.const (reply k)).le i).imp ((i.le (depthD T h.up)).imp
    ((cutD h.up i).mem b.up).neg)

theorem varGood (T : Tree M) (P : M.obj) (k : N M)
    (a : V C d) (q : V C j) (x : V C v) (r : V C u) :
    D C (fun i => Good T P k (d i) (j i) (v i) (u i)) :=
  let m := r.mem q
  let b := availableD T P k r
  (r.mem (V.const T.nodes)).and ((belowD T a r).and
    (((Num.const (finish k)).le (depthD T r)).and
      ((m.and (varClear T k x r)).or
        ((m.and ((r.mem x).and b.neg)).or
          (b.and ((Negative.witnessD T P k r).mem q))))))

theorem ruleD (T : Tree M) (P : M.obj) (k : N M) (L : M.obj)
    (a : V C α) (q : V C j) (w : V C e) (f : V C d) (h : V C u) :
    V C (fun i => localRule T P k L (α i) (j i) (e i) (d i) (u i)) := by
  let X := regionD T P q
  have early : D C (fun i => Early T (d i) (u i)) :=
    (belowD T h f).and ((depthD T h).lt (depthD T f))
  let b := cutD h (Num.const (finish k))
  let y := Negative.witnessD T P k h
  let R := partD (P:=fun i => Positive.Clear T k (region T P (j i))) (resD T q b)
    (varClear T k X.up (V.last C))
  exact V.ite (varGood T P k f q X h)
    (V.ite (availableD T P k h)
      (IU8111.fstD (a.rd (variableWord T k w y (resD T (V.const T.nodes) y) h)))
      (V.ite (varClear T k X h) (IU8111.fstD (a.rd (variableWord T k w b R h)))
        ((selectorD T P L q).rd h)))
    (V.ite early (f.rd (depthD T h).v) (selectD T L h))

theorem actionD (T : Tree M) (P : M.obj) (k : N M) (L : M.obj) (a : V C v) (h : V C u) :
    V C (fun i => action T P k L (v i) (u i)) :=
  let i := Num.const (A:=C) (ask k)
  let b := cutD h i
  let z := (V.const (inverseGraph T k)).rd b
  let x := a.rd z
  V.ite ((depthD T h).le i) (IU8111.fstD (a.rd ((V.const (inverseGraph T k)).rd h)))
    (ruleD T P k L a (IU8111.sndD x) (snocD z i x) (snocD b i (IU8111.fstD x)) h)

end IU8111DC.TreeGame.Challenge.Zero
