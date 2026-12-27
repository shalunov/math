import S8111Project

/-! Definability with varying reply stems and witnesses on the original histories. Each word is used only on its own branch. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Phase
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def yesWord (T : Tree M) (k : N M) (Q X w h : M.obj) :=
  let b := cut h (finish k)
  Positive.word T k w b (Positive.defense T k Q b X) h

def noWord (T : Tree M) (P : M.obj) (k : N M) (w h : M.obj) :=
  Negative.word T k w (Negative.witness T P k h) h

theorem flexibleD (T : Tree M) (k : N M) (w : M.obj) (p : V C u) (r : V C v) (a : V C d) :
    V C (fun j => Positive.word T k w (u j) (v j) (d j)) := by
  have med : V C (fun j => Positive.medium T k w (u j) (v j)) :=
    snocD (V.const w) (Num.const (reply k)) ((p.rd (V.const (reply k).v)).ord r)
  apply drawD (F:=fun j => Positive.row T k w (u j) (v j) (d j)) (depthD T a).v
  let x := V.last C
  exact V.ite (x.mem (V.const (finish k).v)) (med.up.rd x)
    ((a.up.rd x).ord (resD T r.up (cutD a.up (Num.norm x).s)))

theorem yesD (T : Tree M) (k : N M) (Q X w : M.obj) (a : V C u) :
    V C (fun j => yesWord T k Q X w (u j)) :=
  let p := cutD a (Num.const (finish k))
  flexibleD T k w p (Positive.defenseD T k Q X p) a

theorem noD (T : Tree M) (P : M.obj) (k : N M) (w : M.obj) (a : V C u) :
    V C (fun j => noWord T P k w (u j)) :=
  let p := Negative.witnessD T P k a
  flexibleD T k w p (resD T (V.const T.nodes) p) a

theorem Setup.yes (d : Setup c k s A z a Q w f B F X G t)
    (j : Below T f h) (l : finish k ≤ depth T h) (e : Safe T k Q X h) :
    let b := cut h (finish k)
    let R := Positive.defense T k Q b X
    let J := Positive.lifts T k w b R
    Positive.Branch c k s h z a Q w f B F X G b R J ∧
    M.mem h (Positive.domain T b R) ∧ read M J h = yesWord T k Q X w h ∧
    Positive.Lifted c k s z a Q w f b R h (yesWord T k Q X w h) := by
  obtain ⟨o,m,_⟩ := d.matching (d.region.tree.sub _ e.1) j
  obtain ⟨u,r,y⟩ := Positive.safe_lift o d.region e.1 l m e.2
  have b := (Positive.lifts_exact T k w _ _).get r
  rw [b] at y
  exact ⟨u,r,b,y⟩

theorem Setup.no (d : Setup c k s A z a Q w f B F X G t)
    (u : M.mem h T.nodes) (v : Below T f h) (o : Locked T P k Q h) :
    let m := Negative.first T P k h
    let b := Negative.witness T P k h
    let J := Negative.lifts T k w b
    Negative.Family c k s z a Q w f m b (Negative.indices T P k b) J ∧
    M.mem h (Negative.cone T b) ∧ read M J h = noWord T P k w h ∧
    Negative.Lifted c k s z a Q w f m b h (noWord T P k w h) := by
  obtain ⟨_,_,_,j,r⟩ := d.committed u v o
  have y := r.lookup _ j
  have b := (Negative.lifts_exact T k w _).get j
  rw [b] at y
  exact ⟨r,j,b,y⟩

end IU8111DC.TreeGame.Challenge.Phase
