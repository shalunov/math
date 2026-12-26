import IU844Fresh
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b coin D T L n k m l r t V a j u : M} {G : M → M → M → Prop}
set_option maxHeartbeats 22000000
set_option maxRecDepth 6500

def Width (w L m : M) : Prop := m ∈ᵐ w ∧ ∃ u V, App L u V ∧ Graph u m

def FirstLabel (w T n k V l : M) : Prop :=
  l ∈ᵐ w ∧ Decode T n k l V ∧ ∀ z, z ∈ᵐ w → Decode T n k z V → Sub l z

def Roll (w b D T : M) (G : M → M → M → Prop) (n k r l : M) : Prop :=
  ∃ L m u V, G n k L ∧ Width w L m ∧ Block w D n m b r u ∧ App L u V ∧ FirstLabel w T n k V l

theorem Two.unique {a b : M} (a' : Two a) (b' : Two b) (zf : ZF M) : a = b := by
  obtain ⟨x,y,ex,sy,sa⟩ := a'
  obtain ⟨u,v,eu,sv,sb⟩ := b'
  obtain rfl := zf.emptyUnique ex eu
  obtain rfl := zf.succUnique sy sv
  exact zf.succUnique sa sb

theorem Legal.width (leg : Legal w c n L) (zf : ZF M) : ∃ m, Width w L m := by
  obtain ⟨V,u,app⟩ := leg.support zf
  obtain ⟨_,_,_,m,_,_,_,_,_,_,_,hm,_,fs,_,_,gl,_⟩ := leg
  exact ⟨m,hm,u,V,app,((fs u).1 (gl.domain app)).1⟩

theorem Legal.shape (leg : Legal w c n L) (zf : ZF M)
    (wide : Width w L m) (tb : Two b) : ∃ W, FuncSpace m b W ∧ Graph L W := by
  obtain ⟨_,_,_,j,b',W,_,_,_,_,_,_,tb',fs,_,_,gl,_⟩ := leg
  obtain ⟨_,u,V,app,gu⟩ := wide
  have gu' := ((fs u).1 (gl.domain app)).1
  obtain rfl := zf.extSub (gu.sameDomain gu') (gu'.sameDomain gu)
  obtain rfl := tb.unique tb' zf
  exact ⟨W,fs,gl⟩

theorem Width.unique (h : Width w L m) (h' : Width w L j) (leg : Legal w c n L)
    (zf : ZF M) : m = j := by
  obtain ⟨_,s,_,app,g⟩ := h
  obtain ⟨_,t,_,app',g'⟩ := h'
  obtain ⟨_,_,_,d,_,_,_,_,_,_,_,_,_,fs,_,_,gl,_⟩ := leg
  have a := ((fs s).1 (gl.domain app)).1
  have b := ((fs t).1 (gl.domain app')).1
  exact (zf.extSub (g.sameDomain a) (a.sameDomain g)).trans
    (zf.extSub (b.sameDomain g') (g'.sameDomain b))

theorem FO.firstLabel (w T : M) : Internal₄ (FirstLabel w T) := by
  intro α n k V l hn hk hv hl
  unfold FirstLabel Sub
  repeat' first | apply FO.decode | in_step

theorem FO.width (w : M) : Internal₂ (Width w) := by
  intro α L m hl hm
  unfold Width
  repeat' first | apply FO.graph | in_step

theorem Source.defRoll (src : Source w c T G) (b D : M) : Internal₄ (Roll w b D T G) := by
  have dg : Internal₃ G := src.1
  intro α i k r l hi hk hr hl
  unfold Roll
  repeat' first | apply dg | apply FO.width | apply FO.block | apply FO.firstLabel | in_step

theorem Source.total (src : Source w c T G) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (tb : Two b)
    (hn : n ∈ᵐ w) (hk : k ∈ᵐ w) (mr : Maps r w b) :
    ∃ l, Roll w b D T G n k r l := by
  obtain ⟨⟨L,g,_⟩,spec⟩ := src.2 n k hn hk
  obtain ⟨leg,list⟩ := spec L g
  obtain ⟨m,wide⟩ := leg.width zf
  obtain ⟨W,fs,gl⟩ := leg.shape zf wide tb
  obtain ⟨u,hu⟩ := hd.block zf hw hn wide.1 mr
  obtain ⟨V,app⟩ := gl.total ((fs u).2 hu.1)
  obtain ⟨j,hj,dj⟩ := (list.2 V).1 ⟨u,app⟩
  obtain ⟨X,hX⟩ := zf.sep (fun l => Decode T n k l V) w (by apply FO.decode <;> inside)
  obtain ⟨l,hl,mi⟩ := zf.minimum hw (s := X) (fun i hi => ((hX i).1 hi).1)
    ⟨j,(hX j).2 ⟨hj,dj⟩⟩
  obtain ⟨lw,dl⟩ := (hX l).1 hl
  exact ⟨l,L,m,u,V,g,wide,hu,app,lw,dl,fun i hi di => mi i ((hX i).2 ⟨hi,di⟩)⟩

theorem Roll.unique (p : Roll w b D T G n k r l) (q : Roll w b D T G n k r j)
    (src : Source w c T G) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (tb : Two b)
    (hn : n ∈ᵐ w) (hk : k ∈ᵐ w) (mr : Maps r w b) : l = j := by
  obtain ⟨A,i,s,U,ga,wi,hs,su,lp⟩ := p
  obtain ⟨B,m,u,V,gb,wm,hu,uv,jp⟩ := q
  obtain ⟨un,spec⟩ := src.2 n k hn hk
  obtain rfl := un.unique ga gb
  have leg := (spec A ga).1
  obtain rfl := wi.unique wm leg zf
  obtain rfl := hs.single hu zf hw hd hn wi.1 mr.1
  obtain ⟨_,_,gf⟩ := leg.shape zf wi tb
  obtain rfl := gf.unique su uv
  exact zf.extSub (lp.2.2 j jp.1 jp.2.1) (jp.2.2 l lp.1 lp.2.1)

theorem Roll.open_read (p : Roll w b D T G n k r l)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hn : n ∈ᵐ w) :
    ∃ i, i ∈ᵐ w ∧ ∀ t, PrefixEq r t i → Roll w b D T G n k t l := by
  obtain ⟨A,m,u,V,g,wm,hu,r⟩ := p
  obtain ⟨i,hi,e⟩ := hu.open_read zf hw hd hn wm.1
  exact ⟨i,hi,fun t h => ⟨A,m,u,V,g,wm,e t h,r⟩⟩

theorem Roll.unchanged (p : Roll w b D T G n k r l)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (hm : m ∈ᵐ w) (ne : ¬ n = a) (change : SameOff w D a m r t) :
    Roll w b D T G n k t l := by
  obtain ⟨L,j,u,V,g,wj,hu,h⟩ := p
  exact ⟨L,j,u,V,g,wj,hu.unchanged zf hw hd hm wj.1 ne change,h⟩

end IU844
