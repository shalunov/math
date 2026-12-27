import CrossConstruct
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

open IU11121.Forcing.Syntax
variable {S : IU11121.Forcing.Order M.toSets} (B : Presentation S) {N E v r : M.obj}

theorem local_permitted (l : LocalTables B a N E T D) (g : Generic S G) :
    permitted M T a G v ↔ M.mem v (children M N) ∧ (extension B g).mem (g.name v) (g.name N) := by
  have d := g.truth (push v (M.env N)) (.mem 0 1)
  constructor
  · rintro ⟨p,hp,t⟩
    obtain ⟨hv,f⟩ := (l.valid _ _ (g.valid _ hp)).mp t
    exact ⟨hv,d.mpr ⟨_,hp,f⟩⟩
  · rintro ⟨hv,m⟩
    obtain ⟨p,hp,f⟩ := d.mp m
    exact ⟨p,hp,(l.valid _ _ (g.valid _ hp)).mpr ⟨hv,f⟩⟩

theorem local_realized (l : LocalTables B a N E T D) (g : Generic S G)
    (A : Stock (extension B g)) (W : Presentation (tripleOrder A))
    (cn : g.name N = W.carrier) (ed : g.name E = W.edges) : DyadicTables T D a B g A := by
  have ok (v) (hv : permitted M T a G v) : Triple A (g.name v) := by
    apply (W.valid _).mp
    rw [←cn]
    exact ((local_permitted B l g).mp hv).2
  refine ⟨ok,?_,?_⟩
  · intro x hx
    have h : (extension B g).mem x (g.name N) := cn.symm ▸ (W.valid _).mpr hx
    obtain ⟨v,p,_,k,rfl⟩ := (g.members _ _).mp h
    exact ⟨_,(local_permitted B l g).mpr ⟨child_mem k,h⟩,rfl⟩
  · intro v u hv hu
    have d : (extension B g).atPair W.edges (g.name v) (g.name u) ↔
        Seen G (Forces S (edgeExpr M E v u) entryF) := by
      rw [←ed]
      exact (holds_entry (extension B g).toSets (g.name ∘ edgeExpr M E v u)
        (extension B g).laws 0 1 2).symm.trans (g.truth _ _)
    constructor
    · intro k
      obtain ⟨p,hp,f⟩ := d.mp ((W.edge _ _).mpr ⟨ok _ hv,ok _ hu,k⟩)
      exact .inr ⟨p,hp,(l.comparison _ _ _ (g.valid _ hp)).mpr
        ⟨((local_permitted B l g).mp hv).1,((local_permitted B l g).mp hu).1,f⟩⟩
    · rintro (rfl|⟨p,hp,f⟩)
      · exact (tripleOrder A).refl _ (ok _ hv)
      exact ((W.edge _ _).mp (d.mpr ⟨_,hp,((l.comparison _ _ _ (g.valid _ hp)).mp f).2.2⟩)).2.2

theorem persistent_local (o : OrderOn M Q L)
    (b : LocalTables (graph o) a N E T D) : Persist M Q L D a := by
  intro i j x y hx hy l k
  obtain ⟨m,n,f⟩ := (b.comparison _ _ _ hx).mp k
  exact (b.comparison _ _ _ hy).mpr ⟨m,n,IU11121.Forcing.monotone _ _ _ f ⟨hy,hx,l⟩⟩

theorem dyadic_tables_at (a : M.obj) (g : Generic S G) (A : Stock (extension B g)) :
    ∃ N E T D, LocalTables B a N E T D ∧ DyadicTables T D a B g A := by
  obtain ⟨W⟩ := triple_presentation A
  obtain ⟨N,cn⟩ := as_name g W.carrier
  obtain ⟨E,ed⟩ := as_name g W.edges
  obtain ⟨T,D,l⟩ := localized B a N E
  exact ⟨N,E,T,D,l,local_realized B l g A W cn ed⟩

end IU13B2.Dyadic.Cross
