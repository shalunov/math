import IU4102RosterTriangles
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def IncludedAt (B E i x y : V) : Prop :=
  ∃ J T f g, val B x J ∧ val B y T ∧ val J i f ∧ val T i g ∧ hit E i f g

def ForkAt (X R B E i x y : V) : Prop :=
  FirstSplit X R i x y ∧ ¬ IncludedAt B E i x y ∧ ¬ IncludedAt B E i y x

def StrictAt (X R B E i x y : V) : Prop :=
  FirstSplit X R i x y ∧ IncludedAt B E i x y ∧ ¬ IncludedAt B E i y x

theorem FixedBank.includedRead
    {w a L C E W P A G K M X B i x y J T f g : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (xj : val B x J) (yt : val B y T) (jf : val J i f) (tg : val T i g) :
    IncludedAt B E i x y ↔ hit E i f g := by
  refine ⟨?_,fun s => ⟨J,T,f,g,xj,yt,jf,tg,s⟩⟩
  rintro ⟨J',T',f',g',xj',yt',jf',tg',s⟩
  have j := unique h.family xj' xj
  have t' := unique h.family yt' yt
  subst J'; subst T'
  have l := unique ((h.eval x J).mp xj).2.1 jf' jf
  have r := unique ((h.eval y T).mp yt).2.1 tg' tg
  subst f'; subst g'
  exact s

theorem FixedDiagram.inclusionComparison
    {w a L C E Q W P A G K M X B F' R Y q O i x y : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ia : i ∈ a) (dx : x ∈ X) (dy : y ∈ X) :
    rel R i x y ↔ IncludedAt B E i x y ∧ IncludedAt B E i y x := by
  obtain ⟨J,xj⟩ := total h.family dx
  obtain ⟨T,yt⟩ := total h.family dy
  obtain ⟨f,jf⟩ := total ((h.eval x J).mp xj).2.1 ia
  obtain ⟨g,tg⟩ := total ((h.eval y T).mp yt).2.1 ia
  exact (h.cutRead ia xj yt jf tg).trans (and_congr
    (h.toFixedBank.includedRead xj yt jf tg).symm (h.toFixedBank.includedRead yt xj tg jf).symm)

theorem FixedDiagram.physicalTriangles (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O i : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) :
    ∃ x y b d, ForkAt X R B E i x y ∧ StrictAt X R B E i x b ∧ StrictAt X R B E i y b ∧
      ForkAt X R B E i x d ∧ ForkAt X R B E i b d := by
  obtain ⟨x,y,b,d,gx,gy,gb,gd,xy,xb,yb,xd,bd⟩ := rosterTriangles H hw
  obtain ⟨o,j,_,ev,good⟩ := h.toFixedBank.goodPoint H hw ha lad tw
  obtain ⟨px,sx,hx,fx,cx,_⟩ := h.alternatePoint H hw ha lad tw ia ev x gx
  obtain ⟨py,sy,hy,fy,cy,_⟩ := h.alternatePoint H hw ha lad tw ia ev y gy
  obtain ⟨pb,sb,hb,fb,cb,_⟩ := h.alternatePoint H hw ha lad tw ia ev b gb
  obtain ⟨pd,sd,hd,fd,cd,_⟩ := h.alternatePoint H hw ha lad tw ia ev d gd
  have lift {m n l r S T : V} (gm : RealRoster w m) (gn : RealRoster w n)
      (hl : l ∈ X) (hr : r ∈ X) (vl : FirstEntry w a L W i m S) (vr : FirstEntry w a L W i n T)
      (cl : ChangeAt a o i S l) (cr : ChangeAt a o i T r) :
      (RosterFork m n → ForkAt X R B E i l r) ∧ (RosterStrict m n → StrictAt X R B E i l r) := by
    obtain ⟨early,J,T',f,g,lj,rt,jf,tg,u,v⟩ :=
      h.firstFreePair H hw ha lad tw ia ev good gm gn hl hr vl vr cl cr
    have left := (h.toFixedBank.includedRead lj rt jf tg).trans u
    have right := (h.toFixedBank.includedRead rt lj tg jf).trans v
    have split (n' : ¬ RosterSubset n m) : FirstSplit X R i l r :=
      ⟨hl,hr,early,fun same' => n' (v.mp ((h.cutRead ia lj rt jf tg).mp same').2)⟩
    exact ⟨fun e => ⟨split e.2,mt left.mp e.1,mt right.mp e.2⟩,
      fun e => ⟨split e.2,left.mpr e.1,mt right.mp e.2⟩⟩
  exact ⟨px,py,pb,pd,(lift gx gy hx hy fx fy cx cy).1 xy,
    (lift gx gb hx hb fx fb cx cb).2 xb,(lift gy gb hy hb fy fb cy cb).2 yb,
    (lift gx gd hx hd fx fd cx cd).1 xd,(lift gb gd hb hd fb fd cb cd).1 bd⟩

end IU4102.Native
