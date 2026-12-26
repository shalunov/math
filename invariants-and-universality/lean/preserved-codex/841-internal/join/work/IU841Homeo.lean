import IU841Pull

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

variable {P f g : M}
structure Chart (d : Data M) (P f g : M) : Prop where
  space : spec P (fun a => sub a d.w)
  toSubset : fn (el d.C) (el P) f
  toGraph : fn (el P) (el d.C) g
  forward : ∀ x a, ap f x a ↔ charRel d a x
  reverse : ∀ a x, ap g a x ↔ charRel d a x

theorem chart (h : d.Inputs K) : ∃ P f g, Chart d P f g := by
  obtain ⟨P,hp⟩ := h.zf.power d.w
  obtain ⟨g,hg,eg⟩ := collect h.zf P (el d.C) (charRel d) (fun a x => charDef d a x)
    (fun _ t => toChar h ((hp _).mp t)) (fun _ _ _ t => t.2.1)
  have rg : ∀ a x, ap g a x ↔ charRel d a x := fun a x =>
    (eg a x).trans ⟨And.right,fun r => ⟨(hp a).mpr r.1,r⟩⟩
  obtain ⟨f,hf,ef⟩ := swap h.zf hg (fun x hx =>
    (existsUnique_congr fun a => rg a x).mpr (fromChar h hx))
  exact ⟨P,f,g,hp,hf,hg,fun x a => (ef a x).trans (rg a x),rg⟩

theorem agree (h : d.Inputs K) {a b x y n : M} (cx : charRel d a x) (cy : charRel d b y)
    (hn : d.N n) : IU822Internal.DiagProb.agrees y x n ↔
      ∀ i, E i n → (E i a ↔ E i b) := by
  unfold IU822Internal.DiagProb.agrees
  simp only [memDef,app822]
  constructor
  · intro u i hi
    have ni := natSub h.zf hn i hi
    exact (cx.2.2 i ni).symm.trans (((u i hi d.o).symm).trans (cy.2.2 i ni))
  · intro e i hi
    have ni := natSub h.zf hn i hi
    exact sameBit h cy.2.1 cx.2.1 ni ((cy.2.2 i ni).trans
      (((e i hi).symm).trans (cx.2.2 i ni).symm))

theorem openF (h : d.Inputs K) (c : Chart d P f g) {A U : M}
    (op : IU842.opens d.w P A) (iv : IU842.inverseImage f A U) :
    IU822Internal.DiagProb.openCantor U := by
  refine ⟨(subset822 h _).mpr (invInside c.toSubset iv),?_⟩
  intro x hx
  obtain ⟨a,xa,ha⟩ := (iv x).mp ((memDef _ _).mp hx)
  obtain ⟨n,hn,nb⟩ := op.2 a ha
  refine ⟨n,(nat822 h.zf _).mpr hn,?_⟩
  intro y hy ey
  obtain ⟨b,⟨hb,yb⟩,_⟩ := c.toSubset.2 y ((binary822 h _).mp hy)
  exact (memDef _ _).mpr ((iv y).mpr ⟨b,yb,nb b hb
    ((agree h ((c.forward _ _).mp xa) ((c.forward _ _).mp yb) hn).mp ey)⟩)

theorem openG (h : d.Inputs K) (c : Chart d P f g) {A U s : M}
    (hw : d.word s) (cs : d.cyl s A) (iv : IU842.inverseImage g A U) :
    IU842.opens d.w P U := by
  obtain ⟨n,hn,hs⟩ := hw
  refine ⟨invInside c.toGraph iv,?_⟩
  intro a ha
  obtain ⟨x,ax,hx⟩ := (iv a).mp ha
  obtain ⟨xc,sx⟩ := (cs x).mp hx
  refine ⟨n,hn,?_⟩
  intro b hb e
  obtain ⟨y,⟨yc,by'⟩,_⟩ := c.toGraph.2 b hb
  have xy := (agree h ((c.reverse _ _).mp ax) ((c.reverse _ _).mp by') hn).mpr e
  exact (iv b).mpr ⟨y,by',(cs y).mpr ⟨yc,(prefixAgrees h xc hs sx yc).mpr xy⟩⟩

theorem borF (h : d.Inputs K) (c : Chart d P f g) :
    ∀ A, IU842.bor d.w P A → pulls f d.bor A := by
  have H := pullField h.zf c.toSubset (nativeBor h).2
  obtain ⟨B,hB⟩ := pullNamed h.zf f P (nativeBor h).1
  have sig : IU842.sigma d.w P B := by
    refine ⟨fun _ e => ((hB _).mp e).1,?_,?_,?_⟩
    · intro A op
      obtain ⟨U,iv⟩ := (zf842 h.zf).inverseExists (fn842.mpr c.toSubset) A
      exact (hB A).mpr ⟨op.1,U,iv,(bor822 h _).mp
        (IU822Internal.DiagProb.openCantor.borel (zf822 h.zf) (openF h c op iv))⟩
    · intro A ha
      obtain ⟨U,hU,iv⟩ := H.compl A ((hB _).mp ha)
      exact ⟨U,(hB _).mpr hU,iv⟩
    · intro F hf
      obtain ⟨U,hU,iv⟩ := H.unions F (hf.toRange fun _ e => (hB _).mp e)
      exact ⟨U,(hB _).mpr hU,iv⟩
  exact fun A ha => ((hB _).mp (ha.2 B sig)).2

theorem borG (h : d.Inputs K) (c : Chart d P f g) :
    ∀ A, d.bor A → pulls g (IU842.bor d.w P) A := by
  have z := zf842 h.zf
  have H := pullField h.zf c.toGraph (z.borelField P)
  obtain ⟨F,hF,_⟩ := z.borelSet P
  obtain ⟨B,hB⟩ := pullNamed (D := IU842.bor d.w P) h.zf g d.C ⟨F,hF⟩
  have sig : d.sigma B := by
    refine ⟨fun _ e => ((hB _).mp e).1,?_,?_,?_⟩
    · rintro s ⟨n,hn,hs⟩
      obtain ⟨x,hx,sx⟩ := extendWord h hn hs
      obtain ⟨A,ca,_⟩ := IU822Internal.zf_cylinder (zf822 h.zf) x n
      have cs := (cyl822 h hx hs sx A).mp ca
      obtain ⟨U,iv⟩ := z.inverseExists (fn842.mpr c.toGraph) A
      have op := openG h c ⟨n,hn,hs⟩ cs iv
      exact ⟨A,(hB _).mpr ⟨fun _ t => ((cs _).mp t).1,U,iv,op.1,
        fun _ s => s.2.1 _ op⟩,cs⟩
    · intro A ha
      obtain ⟨U,hU,iv⟩ := H.compl A ((hB _).mp ha)
      exact ⟨U,(hB _).mpr hU,iv⟩
    · intro F hf
      obtain ⟨U,hU,iv⟩ := H.unions F ((fn842.mpr hf).toRange fun _ e => (hB _).mp e)
      exact ⟨U,(hB _).mpr hU,(toUn hf).mp iv⟩
  exact fun A ha => ((hB _).mp (ha.2 B sig)).2

theorem compactF (h : d.Inputs K) (c : Chart d P f g) {A U : M}
    (ck : IU842.compact d.w P A) (iv : IU842.inverseImage f A U) : d.compact U := by
  obtain ⟨_,B,op,co⟩ := ck
  refine ⟨invInside c.toSubset iv,?_⟩
  intro x hx xu
  obtain ⟨a,⟨ha,xa⟩,_⟩ := c.toSubset.2 _ hx
  obtain ⟨n,hn,nb⟩ := op.2 a ((co _).mpr ⟨ha,fun t => xu ((iv _).mpr ⟨_,xa,t⟩)⟩)
  obtain ⟨s,hs,sx⟩ := wordPrefix h hx hn
  refine ⟨s,⟨n,hn,hs⟩,sx,?_⟩
  intro y hy sy
  obtain ⟨b,yb,ba⟩ := (iv y).mp hy
  obtain ⟨yc,bp⟩ := apTyped c.toSubset.1 yb
  have xy := (prefixAgrees h hx hs sx yc).mp sy
  exact ((co b).mp (nb b bp ((agree h ((c.forward _ _).mp xa)
    ((c.forward _ _).mp yb) hn).mp xy))).2 ba

theorem imageF (c : Chart d P f g) {A U q : M}
    (mq : moved d d.q q) (iv : IU842.inverseImage f A U) (y : M) :
    (∃ a, E a A ∧ ap q a y) ↔ ∃ x, E x U ∧ ap d.q x y := by
  constructor
  · rintro ⟨a,ha,qa⟩
    obtain ⟨x,cx,qx⟩ := (mq a y).mp qa
    exact ⟨x,(iv _).mpr ⟨a,(c.forward _ _).mpr cx,ha⟩,qx⟩
  · rintro ⟨x,hx,qx⟩
    obtain ⟨a,xa,ha⟩ := (iv x).mp hx
    exact ⟨a,ha,(mq _ _).mpr ⟨x,(c.forward _ _).mp xa,qx⟩⟩

end IU841.Link
