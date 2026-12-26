import IU845BPGame
import IU892DScripts
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}
namespace Category
attribute [local instance] modelBP
variable {P V H K z' : M}

theorem isGraph (hc : IU844.Cantor w c) (xc : x ∈ₘ c) : IU844.Graph x w := by
  obtain ⟨_,_,fs⟩ := hc
  exact ((fs x).mp xc).1

theorem carry (Z : ZF M) (hs : IU844.Graph s n) (sx : Sub s x)
    (gx : IU844.Graph x w) (eq : IU844.PrefixEq x y n) : Sub s y := by
  have e := extendsPrefix Z hs sx gx
  exact insidePrefix Z hs (fun i hi v => (e i hi v).trans (eq i hi v))

theorem openBP (Z : ZF M) (hc : IU844.Cantor w c) (ch : Chart w C c f g)
    (h : IU.SmallTests.OpenIn A c w) (pre : IU844.Preimage f A B) : OpenTapes w C B := by
  refine ⟨fun x xb => ch.mf.1.domain ((pre x).mp xb).choose_spec.2,?_⟩
  intro x xb
  obtain ⟨a,aa,xa⟩ := (pre x).mp xb
  obtain ⟨s,hs,sa,ent⟩ := h.2 a aa
  obtain ⟨n,nw,gs⟩ := word hs
  refine ⟨n,nw,nw,ch.mf.1.domain xa,?_⟩
  intro y yc match'
  obtain ⟨b,yb⟩ := ch.mf.1.total yc
  exact (pre y).mpr ⟨b,ent b (ch.mf.2 _ _ yc yb)
    (carry Z gs sa (isGraph hc (h.1 a aa)) ((ch.pref x y a b n xa yb nw).mp match')),yb⟩

theorem thinBP (Z : ZF M) (hw : Omega w) (hc : IU844.Cantor w c)
    (ch : Chart w C c f g) (h : IU.SmallTests.Nowhere A c w)
    (pre : IU844.Preimage f A B) : Thin w C B := by
  have zf := sameZF Z
  obtain ⟨d,two,fs⟩ := hc
  refine ⟨fun x xb => ch.mf.1.domain ((pre x).mp xb).choose_spec.2,?_⟩
  intro k r kw rc
  obtain ⟨a,ra⟩ := ch.mf.1.total rc
  have ma := (fs a).mp (ch.mf.2 _ _ rc ra)
  obtain ⟨s,ms,sa⟩ := IU.SmallTests.BM.restrict_script (zfBP Z)
    (mapsBP.mp ma) (zf.natSub hw kw)
  obtain ⟨t,⟨b,n,tb,nw,mt⟩,st,avoid⟩ :=
    h.2 s ⟨d,k,two,kw,ms⟩
  have bd := IU844.Two.unique (a := b) tb two zf
  subst b
  have gd := (mapsBP.mpr mt).1
  have gs := (mapsBP.mpr ms).1
  have sub : Sub k n := by
    intro i ik
    obtain ⟨v,p,ps,op⟩ := gs.total ik
    exact gd.domain (y := v) ⟨p,st p ps,op⟩
  obtain ⟨e,u,_,_,sd⟩ := two
  obtain ⟨v,mv,tv⟩ := IU.SmallTests.BM.pad (zfBP Z) mt (zf.natSub hw nw)
    ((sd u).mpr (.inr rfl))
  have vc := (fs v).mpr (mapsBP.mpr mv)
  obtain ⟨y,vy⟩ := ch.mg.1.total vc
  have yv := (ch.inv y v).mpr vy
  have sv : Sub s v := fun p ps => tv _ (st _ ps)
  have gv := (mapsBP.mpr mv).1
  have av : IU844.PrefixEq a v k := fun i ik q =>
    (extendsPrefix Z gs sa ma.1 i ik q).symm.trans (extendsPrefix Z gs sv gv i ik q)
  refine ⟨n,y,nw,ch.mf.1.domain yv,sub,(ch.pref _ _ _ _ _ ra yv kw).mpr av,?_⟩
  intro x _ yx xb
  obtain ⟨u,ua,xu⟩ := (pre x).mp xb
  exact avoid u ua (carry Z gd tv gv ((ch.pref _ _ _ _ _ yv xu nw).mp yx))

theorem hasBP (Z : ZF M) (hw : Omega w) (hc : IU844.Cantor w c)
    (ch : Chart w C c f g) (h : IU.SmallTests.BaireIn A c w)
    (pre : IU844.Preimage f A V) : HasBP w C V := by
  obtain ⟨_,O,E,ho,⟨_,F,hF,thin,cover⟩,agree⟩ := h
  obtain ⟨B,b⟩ := (sameZF Z).preimage ch.mf.1 O
  have gf := graphBP.mpr hF
  obtain ⟨G,gg,e⟩ := (sameZF Z).pulled ch.mf gf
  refine ⟨B,G,openBP Z hc ch ho b,⟨?_,gg.2⟩,?_⟩
  · intro p pg
    obtain ⟨i,S,iw,op⟩ := gg.1 p pg
    obtain ⟨T,it⟩ := gf.total iw
    exact ⟨i,S,iw,thinBP Z hw hc ch (thin i T (get.mp it))
      (e i T S it ⟨p,pg,op⟩),op⟩
  intro x xc bad
  obtain ⟨a,xa⟩ := ch.mf.1.total xc
  have ae : a ∈ₘ E := Classical.byContradiction fun ne => bad
    ((pre.iff_of_app ch.mf xa).trans ((agree a ne).trans (b.iff_of_app ch.mf xa).symm))
  obtain ⟨i,T,it,at'⟩ := cover a ae
  obtain ⟨S,is'⟩ := gg.total (gf.domain (get.mpr it))
  exact ⟨i,S,is',((e i T S (get.mpr it) is').iff_of_app ch.mf xa).mpr at'⟩
end Category
end IU845.Join
