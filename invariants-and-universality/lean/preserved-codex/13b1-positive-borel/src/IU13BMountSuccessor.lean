import IU13BMountTop
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {B φ σ ρ e α N Y L R : M.obj}

/-- Consumable at the *next* step, with the same map and actual stocks. -/
structure Next (M : ZFCModel.{0}) (P B φ F H X j A s e D ρ σ : M.obj) : Prop extends
    Built M P B φ F H X j where
  arrow : Elementary M A X s
  internal : M.mem s X
  enumeration : M.mem e X ∧ M.Map e M.omega A ∧ M.Onto e M.omega A
  countable : ∃ f, M.mem f X ∧ M.Map f M.omega s ∧ M.Onto f M.omega s
  image : M.app j s = F
  point : M.app s ρ = φ
  common : ∀ x, M.mem x D → M.app s x = M.app σ x
  commutes : ∀ x, M.mem x A → M.app j (M.app s x) = M.app F x

theorem map_enumeration (l : HasLists M X X) (tx : M.isTrans X) (sx : M.mem s X)
    (m : M.Map s A X) (h : M.Map e M.omega A) (o : M.Onto e M.omega A) :
    ∃ f, M.mem f X ∧ M.Map f M.omega s ∧ M.Onto f M.omega s := by
  obtain ⟨R,r⟩ := M.relate M.omega s (push s (M.env e))
    (fun u => ∃ x y, M.atPair (u 3) (u 0) x ∧ M.atPair (u 2) x y ∧ u 1 = M.ordered x y)
    (by sets16410)
  change M.Rel M.omega s R (fun i z => ∃ x y, M.atPair e i x ∧ M.atPair s x y ∧ z = M.ordered x y) at r
  obtain ⟨f,g,p⟩ := select r (by
    intro i iw
    have a := h.2 i iw
    have b := (m.2 _ a.1).2
    exact ⟨_,b,_,_,a.2,b,rfl⟩)
  refine ⟨f,all_lists_below l (tx _ sx) _ g,g,?_⟩
  intro z zs
  obtain ⟨x,xa,rfl⟩ := m.1 _ zs
  obtain ⟨i,iw,rfl⟩ := o _ xa
  obtain ⟨y,t,a,b,q⟩ := p _ iw
  rw [←map_at h a] at b q
  exact ⟨i,iw,by rw [q,map_at m b]⟩

theorem Built.next (h : Built M P B φ F H X j) (tp : M.isTrans P)
    (bt : M.isTrans B) (bs : SourceClosed M B)
    (ta : M.isTrans A) (ra : M.mem ρ A) (da : M.sub D A)
    (me : M.Map e M.omega A) (o : M.Onto e M.omega A)
    (f : Elementary M A P F) (q : M.app F ρ = φ)
    (agree : ∀ i, M.mem i D → M.app F i = M.app σ i ∧ M.mem (M.app σ i) B) :
    ∃ s, Next M P B φ F H X j A s e D ρ σ := by
  obtain ⟨ab,eb⟩ := bs A e me o ta
  obtain ⟨s,sx,m,y,r⟩ := h.preimage tp bt ab f
  refine ⟨s,h,m,sx,⟨h.low _ eb,me,o⟩,
    map_enumeration h.lists h.stock.trans sx m.1 me o,y,?_,?_,r⟩
  · exact h.elem.2.1 _ _ (m.1.2 _ ra).1 h.mark.1 ((r _ ra).trans (q.trans h.mark.2.symm))
  intro i id'
  obtain ⟨eq,bi⟩ := agree _ id'
  exact h.elem.2.1 _ _ (m.1.2 _ (da _ id')).1 (h.low _ bi)
    ((r _ (da _ id')).trans (eq.trans (h.fixed _ bi).symm))

theorem Next.fiber {κ Λ K' F' : M.obj}
    (h : Next M P B φ F H X j A s e D ρ σ) (xl : M.mem Λ X) (xk : M.mem K' X)
    (table : Cylinders M κ Λ F' K') (cc : StageComplete M X κ Λ K') :
    PairFiber M κ Λ F' :=
  lists_fiber h.stock.toFiniteCore h.bounds h.lists xl xk table cc
end IU13B1.Neeman
