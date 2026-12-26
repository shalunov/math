import IU841Stage

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

def orient (first : Bool) (x y p : M) := if first then op x y p else op y x p

def answer (d : Data M) (first : Bool) (s p v : M) :=
  ∃ x y r, orient first x y p ∧ weave d x y r ∧ ap s r v

theorem answerDef (d : Data M) (first : Bool) (s : M) {α : Type} {p v : (α → M) → M}
    (hp : Form.V p) (hv : Form.V v) : Form.P (fun t => answer d first s (p t) (v t)) := by
  apply Form.ex
  apply Form.ex
  apply Form.ex
  apply Form.both
  · cases first <;> exact Form.opDef (Form.varAt _) (Form.varAt _)
      (Form.liftV (Form.liftV (Form.liftV hp)))
  exact Form.both (weaveDef d (Form.varAt _) (Form.varAt _) (Form.varAt _))
    (Form.apDef (Form.param _) (Form.varAt _) (Form.liftV (Form.liftV (Form.liftV hv))))

theorem answerUnique (h : d.ZF) {s p v v' : M} {first : Bool} (hs : fn d.hist d.N s)
    (a : answer d first s p v) (b : answer d first s p v') : v = v' := by
  obtain ⟨x,y,r,o,w,sv⟩ := a
  obtain ⟨x',y',r',o',w',sv'⟩ := b
  have e : x = x' ∧ y = y' := by
    cases first
    · exact And.symm (opUnique (x := y) (y := x) (x' := y') (y' := x') o o')
    · exact opUnique o o'
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨_,_,fr⟩ := (apTyped hs.1 sv).1
  obtain ⟨_,_,fr'⟩ := (apTyped hs.1 sv').1
  obtain rfl := graphExt h fr.1 fr'.1 (fun i c => (w i c).trans (w' i c).symm)
  exact apUnique hs sv sv'

theorem stageStrategy (h : d.ZF) {s : M} (hs : fn d.hist d.N s) (l : M) (first : Bool) :
    ∃ t, IU842.fn t (IU842.stage d.z d.w l) (IU842.N d.w) ∧
      ∀ p v, ap t p v → ∀ a, answer d first s p a → v = a := by
  obtain ⟨H,hH⟩ := (zf842 h).stageSet l
  let A := answer d first s
  let F (p v : M) := E p H ∧ (A p v ∨ (v = d.z ∧ ¬∃ u, A p u))
  have df : ∀ {α : Type} {x y : (α → M) → M}, Form.V x → Form.V y →
      Form.P (fun v => F (x v) (y v)) := by
    intro α x y hx hy
    apply Form.both (Form.mem hx (Form.param _))
    apply Form.either (answerDef d first s hx hy)
    apply Form.both (Form.equal hy (Form.param _))
    apply Form.neg
    apply Form.ex
    exact answerDef d first s (Form.liftV hx) (Form.varAt _)
  have ht : ∀ p v, F p v → E p H ∧ E v d.w := by
    rintro p v ⟨hp,⟨_,_,_,_,_,sv⟩|⟨rfl,_⟩⟩
    · exact ⟨hp,(apTyped hs.1 sv).2⟩
    · exact ⟨hp,h.inductiveNat.1⟩
  obtain ⟨t,rt,et⟩ := h.graphSet F df ht
  have agree : ∀ p v, ap t p v → ∀ a, A p a → v = a := by
    intro p v pv a ha
    rcases ((et p v).mp pv).2 with av | hv
    · exact answerUnique h hs av ha
    · exact (hv.2 ⟨a,ha⟩).elim
  refine ⟨t,?_,agree⟩
  apply IU842.fn.dom (P := el H) (Q := IU842.N d.w) _ (fun p => (hH p).symm)
  refine ⟨rt,?_⟩
  intro p hp
  by_cases e : ∃ u, A p u
  · obtain ⟨u,hu⟩ := e
    exact ⟨u,(et _ _).mpr ⟨hp,.inl hu⟩,fun v pv => agree p v pv u hu⟩
  · exact ⟨d.z,(et _ _).mpr ⟨hp,.inr ⟨rfl,e⟩⟩,fun v pv =>
      (((et p v).mp pv).2.resolve_left fun av => e ⟨v,av⟩).1⟩

theorem ad842 (h : d.ZF) (ad : d.AD) : IU842.AD d.w := by
  have z := zf842 h
  apply z.AD_iff_fullAD.mpr
  intro A ha
  obtain ⟨B,hB,eB⟩ := payoffWeave h ha
  obtain ⟨u,s,hu,turn,hs,win⟩ := ad B hB
  by_cases e : E d.z u
  · obtain ⟨t,ht,agree⟩ := stageStrategy h hs d.z true
    left
    refine ⟨t,ht,?_⟩
    intro x y px py leg
    have hx : fn d.N d.N x := fn842.mp px
    have hy : fn d.N d.N y := fn842.mp py
    obtain ⟨f,hf,w⟩ := playWeave h hx hy
    refine (eB _ _ _ hx hy hf w).mp ((win f hf ?_).mpr e)
    intro n r v hn hr rf sv
    obtain ⟨i,l,hl,et,rfl|sn⟩ := parity h turn n (hu _ hn)
    · obtain ⟨j,a,b,p,c,lag,sa,ax,sb,by',op,tc,xc⟩ := leg i hl.1
      obtain rfl := (lag.resolve_right (fun t => t.1 rfl)).2
      have wr := weaveHist h hx hy hf w hl (.inl ⟨rfl,rfl⟩) hl.2.2.1
        (fn842.mp sa) ax (fn842.mp sb) by' hr rf
      have cv := agree p c tc v ⟨a,b,r,op,wr,sv⟩
      exact (w _ _).mpr ((evenLetter h hl _ _ _).mpr (cv ▸ xc))
    · exact ((turn l n hl.2.2.1 sn).mp hn (et.mpr e)).elim
  · obtain ⟨t,ht,agree⟩ := stageStrategy h hs d.w false
    right
    refine ⟨t,ht,?_⟩
    intro x y px py leg entry
    have hx : fn d.N d.N x := fn842.mp px
    have hy : fn d.N d.N y := fn842.mp py
    obtain ⟨f,hf,w⟩ := playWeave h hx hy
    refine e ((win f hf ?_).mp ((eB _ _ _ hx hy hf w).mpr entry))
    intro n r v hn hr rf sv
    obtain ⟨i,l,hl,et,rfl|sn⟩ := parity h turn n (hu _ hn)
    · exact (e (et.mp hn)).elim
    · obtain ⟨j,b,a,p,c,lag,sb,by',sa,ax,op,tc,yc⟩ := leg i hl.1
      have sj := (lag.resolve_left (fun t => z.wne t.1)).2
      have wr := weaveHist h hx hy hf w hl (.inr ⟨sj,sn⟩) (hu _ hn)
        (fn842.mp sa) ax (fn842.mp sb) by' hr rf
      have cv := agree p c tc v ⟨a,b,r,op,wr,sv⟩
      exact (w _ _).mpr ((oddLetter h hl sn _ _ _).mpr (cv ▸ yc))

end IU841.Link
