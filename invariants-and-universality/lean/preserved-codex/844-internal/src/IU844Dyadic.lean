import IU844SparseTest

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c q τ coin D n m a b x y t r s H U V : M}
set_option maxHeartbeats 16500000

theorem Equip.into (p : Equip a b) (q : Equip x b) (zf : ZF M) : Injection x a := by
  obtain ⟨f,hf,inj⟩ := p
  obtain ⟨g,hg,ig⟩ := q
  let R := fun i j => ∃ k, App g i k ∧ App f j k
  have dR : Internal₂ R := by
    intro α i j hi hj
    unfold R
    inside
  have tR : ∀ i, i ∈ᵐ x → ∃! j, R i j := by
    intro i hi
    obtain ⟨k,hk⟩ := hg.1.1.total hi
    obtain ⟨j,_,hj⟩ := hf.2 k (hg.1.2 i k hi hk)
    refine ⟨j,⟨k,hk,hj⟩,?_⟩
    rintro j' ⟨v,gv,fv⟩
    obtain rfl := hg.1.1.unique hk gv
    exact inj j' j k fv hj
  obtain ⟨u,gu,ru⟩ := zf.graphOf R x dR tR
  refine ⟨u,⟨gu,?_⟩,?_⟩
  · intro i j _ app
    obtain ⟨_,_,_,fj⟩ := (ru i j).1 app
    exact hf.1.1.domain fj
  · intro i j k app app'
    obtain ⟨_,l,il,kl⟩ := (ru i k).1 app
    obtain ⟨_,l',jl',kl'⟩ := (ru j k).1 app'
    obtain rfl := hf.1.1.unique kl kl'
    exact ig i j l il jl'

theorem Dyadic.unique (h : Dyadic w n a) (g : Dyadic w n b) (zf : ZF M) (hw : Omega w) :
    a = b := by
  obtain ⟨d,hd,⟨p,hp,ed⟩,rd⟩ := h
  obtain ⟨e,he,⟨u,hu,ee⟩,re⟩ := g
  obtain rfl := zf.ext p u fun x => (hp x).trans (hu x).symm
  rcases zf.trichotomy hw hd he with k|rfl|k
  · exact False.elim (zf.noLarger hw hd he k (ed.into ee zf))
  · exact zf.ext a b fun r => (rd r).trans (re r).symm
  · exact False.elim (zf.noLarger hw he hd k (ee.into ed zf))

theorem Dyadic.inhabited (h : Dyadic w n a) (zf : ZF M) (hw : Omega w) : InhabitedSet a := by
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨o,so,ow⟩ := hw.1.2 z zw
  obtain ⟨r,p⟩ := zf.ordered z o
  obtain ⟨d,_,_,read⟩ := h
  have prod : Product z d z := by
    intro i
    exact ⟨fun h' => absurd h' (hz i),fun ⟨j,_,hj,_⟩ => absurd hj (hz j)⟩
  exact ⟨r,(read r).2 ⟨z,o,z,⟨zw,ow,⟨z,so.mem⟩,p⟩,zw,
    ⟨z,prod,emptyEquip hz hz⟩,so.mem⟩⟩

theorem Fair.eps (hf : Fair w c coin) (zf : ZF M) (hw : Omega w) (hn : n ∈ᵐ w) :
    ∃ ε, Epsilon w n ε ∧ Positive w ε := by
  obtain ⟨t,ht⟩ := hf.point zf hw
  obtain ⟨i,si,hi⟩ := hw.1.2 n hn
  obtain ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain ⟨U,a,_,app,dy⟩ := hf.2 j t hj ht
  obtain ⟨_,_,law⟩ := hf.1.1
  exact ⟨a,⟨i,j,si,sj,dy⟩,law.2.2.1 U a (law.2.1.domain app) app,dy.inhabited zf hw⟩

theorem Cantor.flip (hc : Cantor w c) (zf : ZF M) (ht : t ∈ᵐ c) (hn : n ∈ᵐ w)
    (sm : Succ n m) : ∃ u, u ∈ᵐ c ∧ PrefixEq t u n ∧ ¬ PrefixEq t u m := by
  obtain ⟨d,⟨z,o,ez,so,sd⟩,h⟩ := hc
  have mt := (h t).1 ht
  obtain ⟨k,hk⟩ := mt.1.total hn
  have opp : ∃ b, b ∈ᵐ d ∧ ¬ k = b := by
    by_cases e : k = z
    · exact ⟨o,sd.mem,fun ko => ez z ((ko.symm.trans e) ▸ so.mem)⟩
    · exact ⟨z,sd.sub z so.mem,e⟩
  obtain ⟨b,bd,ne⟩ := opp
  let R := fun i v => (i = n ∧ v = b) ∨ (¬ i = n ∧ App t i v)
  have dR : Internal₂ R := by
    intro α x y hx hy
    unfold R
    inside
  have tot : ∀ i, i ∈ᵐ w → ∃! v, R i v := by
    intro i hi
    by_cases e : i = n
    · exact ⟨b,.inl ⟨e,rfl⟩,fun _ g => g.elim And.right (fun a => absurd e a.1)⟩
    · obtain ⟨v,hv,un⟩ := mt.1.2 i hi
      exact ⟨v,.inr ⟨e,hv⟩,fun y g => g.elim (fun a => absurd a.1 e) (fun a => un y a.2)⟩
  obtain ⟨u,gu,rep⟩ := zf.graphOf R w dR tot
  refine ⟨u,(h u).2 ⟨gu,?_⟩,?_,?_⟩
  · intro i v hi app
    rcases ((rep i v).1 app).2 with ⟨_,rfl⟩|⟨_,g⟩
    · exact bd
    · exact mt.2 i v hi g
  · intro i hi v
    have e : ¬ i = n := fun l => zf.not_mem_self _ (l ▸ hi)
    exact ⟨fun g => (rep i v).2 ⟨mt.1.domain g,.inr ⟨e,g⟩⟩,
      fun g => ((((rep i v).1 g).2).resolve_left (fun a => e a.1)).2⟩
  · intro eq
    exact ne (gu.unique ((eq n sm.mem k).1 hk) ((rep n b).2 ⟨hn,.inl ⟨rfl,rfl⟩⟩))

theorem RSum.mono (h : RSum w a b x) (g : RSum w r s y) (ar : Sub a r) (bs : Sub b s) :
    Sub x y := by
  intro i hi
  apply (g i).2
  rcases (h i).1 hi with l|l|⟨u,v,t,hu,hv,k⟩
  · exact .inl (ar _ l)
  · exact .inr (.inl (bs _ l))
  · exact .inr (.inr ⟨u,v,t,ar u hu,bs v hv,k⟩)

theorem Fair.split (hf : Fair w c coin) (zf : ZF M) (hw : Omega w) (hc : Cantor w c)
    (hn : n ∈ᵐ w) (sm : Succ n m) (d : Dyadic w n a) (e : Dyadic w m b) :
    ∃ v, RSum w b b v ∧ Sub v a := by
  obtain ⟨t,ht⟩ := hf.point zf hw
  obtain ⟨u,hu,eq,ne⟩ := hc.flip zf ht hn sm
  have hm := zf.smem hw hn sm
  obtain ⟨A,a',ha,app,da⟩ := hf.2 n t hn ht
  obtain ⟨B,b',hb,bp,db⟩ := hf.2 m t hm ht
  obtain ⟨C,c',hc',cp,dc⟩ := hf.2 m u hm hu
  obtain rfl := d.unique da zf hw
  obtain rfl := e.unique db zf hw
  obtain rfl := e.unique dc zf hw
  obtain ⟨E,_,law⟩ := hf.1.1
  have bd := law.2.1.domain bp
  have cd := law.2.1.domain cp
  have dis : Disj B C := by
    intro r br cr
    exact ne ((((hb r).1 br).2).trans (((hc' r).1 cr).2.symm))
  obtain ⟨P,hp,pe⟩ := law.1.union zf hw bd cd
  obtain ⟨v,vp⟩ := law.2.1.total pe
  refine ⟨v,law.2.2.2.2.1 B C P b b v bd cd dis hp bp cp vp,law.mono zf hw ?_ vp app⟩
  intro r hr
  apply (ha r).2
  rcases (hp r).1 hr with k|k
  · obtain ⟨hrc,p⟩ := (hb r).1 k
    exact ⟨hrc,p.shorten sm.sub⟩
  · obtain ⟨hrc,p⟩ := (hc' r).1 k
    exact ⟨hrc,eq.trans (p.shorten sm.sub)⟩

end IU844
