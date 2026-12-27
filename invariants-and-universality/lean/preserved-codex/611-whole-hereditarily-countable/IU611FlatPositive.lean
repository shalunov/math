import IU611FlatRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Interprets (J : Inclusion N M) (c r : M.obj) (G B : N.obj) :=
  ∀ A', Meets N G A' → Traceable J G A' →
    ∀ x y, M.mem x c → M.mem y c → Records J G A' x y →
      (Hit N G A' (N.atPair B N.empty) ↔ M.atPair r x y)

theorem positiveSelf (dc : DCR M) (hc : Cantor M c) (er : EquivalenceOn M c r)
    (cl : LocalClosure J C) (k : Flat N C U A S V G)
    (name : Interprets J c r G B') (hw : N.mem W G) (pos : N.atPair B' N.empty W)
    (hp : N.mem P S) (hq : N.mem Q S) (prod : Product N P Q W)
    (sq : Product N P P I) {a' : N.obj → Prop} (g : Meets N G a') (tr : Traceable J G a')
    (hit : a' I) (hx : M.mem x c) (hy : M.mem y c) (xy : Records J G a' x y) :
    M.atPair r x y := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,b,h,neg⟩ := (negHit g (B:=N.atPair B' N.empty) (by repeat' foStep)).mpr
    (fun e => bad ((name _ g tr _ _ hx hy xy).mp e))
  obtain ⟨i,mi,_,li,si⟩ := g.joint b (k.gridAt hp hp sq) h hit
  obtain ⟨H,t,sh,sp⟩ := flatSmall k cl
  obtain ⟨w,pr⟩ := productExists i Q
  have mw := k.triAt t mi hq pr
  obtain ⟨a'',m,u,l⟩ := actualFilter dc hc sh sp mw
  have face (o : Bool) : Image N H (SideLe N o) a'' W := by
    refine ⟨_,mw,l,?_⟩
    intro x y z h
    obtain ⟨f,s⟩ := (productPair pr).mp h
    refine (productPair prod).mpr ⟨?_,s⟩
    cases o
    · exact ((productPair sq).mp (si _ f)).1
    exact ((productPair sq).mp (si _ f)).2
  have vert : Image N H (PairLe N) a'' i :=
    ⟨_,mw,l,fun _ _ h => ((productPair pr).mp h).1⟩
  have recs (o : Bool) := filterRecords J hc k.hc k.live
    ((k.proj t o).meets m) ((k.proj t o).traced u)
    (fun _ => decideGrid k.hc k.inside k.cond k.grid)
  obtain ⟨x,v,hx,hv,left⟩ := recs false
  obtain ⟨y,d,hy,hd,right⟩ := recs true
  obtain ⟨rfl,pair⟩ := readFromThree k t m hc hv hd left right
  have side (o : Bool) := (name _ ((k.proj t o).meets m) ((k.proj t o).traced u))
  have rv := (side false _ _ hx hv left).mp ⟨_,hw,face false,pos⟩
  have sv := (side true _ _ hy hv right).mp ⟨_,hw,face true,pos⟩
  have cm := (k.vertical t).meets m
  obtain ⟨_,mp,hp',e⟩ := (name _ cm ((k.vertical t).traced u) _ _ hx hy pair).mpr
    (er.2.2.2 _ _ _ hx hv hy rv (er.2.2.1 _ _ hy hv sv))
  obtain ⟨_,mq,_,f,j⟩ := cm.joint mi mp vert hp'
  exact neg _ mq (fun _ h => li _ (f _ h)) _ mp j e

end IU611.Fusion
